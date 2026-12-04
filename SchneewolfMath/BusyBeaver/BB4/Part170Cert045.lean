import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c3219M : Machine 4 := unpackMachine4 6156933217
noncomputable def c3219tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xa8700f7ca9766603de6850ec80f79a19ce603de68400045a3281000003c5a5733980f79a14394001ef433340007bd07650001ef4000280078a0000000006000001e2d1809cd0001ef400000003281
noncomputable def c3219tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xa8700075474394000287c05400f1737ccd0000287dcaa00003839cd0000287dd940000a1f9a280000e0d0ec800745e01500000e0f339800745e000a78b503a739800745e7666001d17b28a0000383
noncomputable def c3219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089678) c3219tl c3219tr
noncomputable def c3219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1e278b40038000), (unpackWindows 12 3 5 0x43b2eccf339ce732a1c8729d9466689cd002a00028000), c3219t⟩
theorem c3219tl_closed : every (GhostNGram.checkLocal c3219M c3219S 2) c3219tl.values = true := by
  decide +kernel
theorem c3219tr_closed : every (GhostNGram.checkLocal c3219M c3219S 2) c3219tr.values = true := by
  decide +kernel
theorem c3219t_closed : every (GhostNGram.checkLocal c3219M c3219S 2) c3219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089678) c3219tl c3219tr (by decide +kernel) c3219tl_closed c3219tr_closed
noncomputable def c3219 : VerifiedNonhalting4 := ⟨c3219M,
  GhostNGram.check_neverHalts c3219M c3219S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3219t_closed)⟩
noncomputable def c3220M : Machine 4 := unpackMachine4 8716933217
noncomputable def c3220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd30380f10fc40fd33c03f000c0c303cc0ff0
noncomputable def c3220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cfcccf0f33338fcec0cf3f3
noncomputable def c3220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3220tl c3220tr
noncomputable def c3220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3220t⟩
theorem c3220tl_closed : every (GhostNGram.checkLocal c3220M c3220S 1) c3220tl.values = true := by
  decide +kernel
theorem c3220tr_closed : every (GhostNGram.checkLocal c3220M c3220S 1) c3220tr.values = true := by
  decide +kernel
theorem c3220t_closed : every (GhostNGram.checkLocal c3220M c3220S 1) c3220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3220tl c3220tr (by decide +kernel) c3220tl_closed c3220tr_closed
noncomputable def c3220 : VerifiedNonhalting4 := ⟨c3220M,
  GhostNGram.check_neverHalts c3220M c3220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3220t_closed)⟩
noncomputable def c3221M : Machine 4 := unpackMachine4 9997413217
noncomputable def c3221tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x318c0000c08002a62e9a92cec00526a6d3b00149a90000000ca0400045a328100000000600000262d180000a00262a00000131695
noncomputable def c3221tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15404c5cde7698000b520154000120e7650000a27000a98b54380598131b3a9d8c0000c0ad3b0000302000a0001438b3b0009546
noncomputable def c3221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3050232087298) c3221tl c3221tr
noncomputable def c3221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26298b40048000), (unpackWindows 9 3 5 0x5a762ced3b4c059cec6b18c63180028000), c3221t⟩
theorem c3221tl_closed : every (GhostNGram.checkLocal c3221M c3221S 2) c3221tl.values = true := by
  decide +kernel
theorem c3221tr_closed : every (GhostNGram.checkLocal c3221M c3221S 2) c3221tr.values = true := by
  decide +kernel
theorem c3221t_closed : every (GhostNGram.checkLocal c3221M c3221S 2) c3221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3050232087298) c3221tl c3221tr (by decide +kernel) c3221tl_closed c3221tr_closed
noncomputable def c3221 : VerifiedNonhalting4 := ⟨c3221M,
  GhostNGram.check_neverHalts c3221M c3221S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3221t_closed)⟩
noncomputable def c3222M : Machine 4 := unpackMachine4 9998213217
noncomputable def c3222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c02f3080f10fc43fd3fc0c3100c0cf00fc0f31
noncomputable def c3222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f3f3c03f0cf3f3b0333038f0e333b0f3
noncomputable def c3222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c3222tl c3222tr
noncomputable def c3222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3222t⟩
theorem c3222tl_closed : every (GhostNGram.checkLocal c3222M c3222S 1) c3222tl.values = true := by
  decide +kernel
theorem c3222tr_closed : every (GhostNGram.checkLocal c3222M c3222S 1) c3222tr.values = true := by
  decide +kernel
theorem c3222t_closed : every (GhostNGram.checkLocal c3222M c3222S 1) c3222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c3222tl c3222tr (by decide +kernel) c3222tl_closed c3222tr_closed
noncomputable def c3222 : VerifiedNonhalting4 := ⟨c3222M,
  GhostNGram.check_neverHalts c3222M c3222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3222t_closed)⟩
noncomputable def c3223M : Machine 4 := unpackMachine4 9998373217
noncomputable def c3223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0bcc20ff43f100f7c023cc4ff030c4cf000c00f00fc00f1
noncomputable def c3223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfcc3f00f303cf0fc3cf033cccccce3038f0e3f3b3f3
noncomputable def c3223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c3223tl c3223tr
noncomputable def c3223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3223t⟩
theorem c3223tl_closed : every (GhostNGram.checkLocal c3223M c3223S 1) c3223tl.values = true := by
  decide +kernel
theorem c3223tr_closed : every (GhostNGram.checkLocal c3223M c3223S 1) c3223tr.values = true := by
  decide +kernel
theorem c3223t_closed : every (GhostNGram.checkLocal c3223M c3223S 1) c3223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c3223tl c3223tr (by decide +kernel) c3223tl_closed c3223tr_closed
noncomputable def c3223 : VerifiedNonhalting4 := ⟨c3223M,
  GhostNGram.check_neverHalts c3223M c3223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3223t_closed)⟩
noncomputable def c3224M : Machine 4 := unpackMachine4 9999013217
noncomputable def c3224tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x39ce0000e08002a62e9a92cee00526a6f3b80149a90000000ca0400045a328100000000600000262d180000a00262a00000131695
noncomputable def c3224tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15404c5cde7798000bd20154000120e7750000a27000a98b54380598131bba9dce0000e0af3b8000382000a0001438b3b8009546
noncomputable def c3224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3192100225922) c3224tl c3224tr
noncomputable def c3224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26298b40048000), (unpackWindows 9 3 5 0x5e772cef3bcc059cee7b9ce739c0028000), c3224t⟩
theorem c3224tl_closed : every (GhostNGram.checkLocal c3224M c3224S 2) c3224tl.values = true := by
  decide +kernel
theorem c3224tr_closed : every (GhostNGram.checkLocal c3224M c3224S 2) c3224tr.values = true := by
  decide +kernel
theorem c3224t_closed : every (GhostNGram.checkLocal c3224M c3224S 2) c3224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3192100225922) c3224tl c3224tr (by decide +kernel) c3224tl_closed c3224tr_closed
noncomputable def c3224 : VerifiedNonhalting4 := ⟨c3224M,
  GhostNGram.check_neverHalts c3224M c3224S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3224t_closed)⟩
noncomputable def c3225M : Machine 4 := unpackMachine4 9999813217
noncomputable def c3225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203c43f10ff4c3100c0cf00fc0f31
noncomputable def c3225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f00fc33cfceffc8c0e333b033
noncomputable def c3225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3225tl c3225tr
noncomputable def c3225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3225t⟩
theorem c3225tl_closed : every (GhostNGram.checkLocal c3225M c3225S 1) c3225tl.values = true := by
  decide +kernel
theorem c3225tr_closed : every (GhostNGram.checkLocal c3225M c3225S 1) c3225tr.values = true := by
  decide +kernel
theorem c3225t_closed : every (GhostNGram.checkLocal c3225M c3225S 1) c3225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3225tl c3225tr (by decide +kernel) c3225tl_closed c3225tr_closed
noncomputable def c3225 : VerifiedNonhalting4 := ⟨c3225M,
  GhostNGram.check_neverHalts c3225M c3225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3225t_closed)⟩
noncomputable def c3226M : Machine 4 := unpackMachine4 9999973217
noncomputable def c3226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfccbcf20ff43f10cf7c323cc4ff030c4cf000c00f00fc00f1
noncomputable def c3226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf3cfcfc33f00fcc3cccfc3cf033cccccce3038f0e3f3b3f3
noncomputable def c3226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3226tl c3226tr
noncomputable def c3226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3226t⟩
theorem c3226tl_closed : every (GhostNGram.checkLocal c3226M c3226S 1) c3226tl.values = true := by
  decide +kernel
theorem c3226tr_closed : every (GhostNGram.checkLocal c3226M c3226S 1) c3226tr.values = true := by
  decide +kernel
theorem c3226t_closed : every (GhostNGram.checkLocal c3226M c3226S 1) c3226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3226tl c3226tr (by decide +kernel) c3226tl_closed c3226tr_closed
noncomputable def c3226 : VerifiedNonhalting4 := ⟨c3226M,
  GhostNGram.check_neverHalts c3226M c3226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3226t_closed)⟩
noncomputable def c3227M : Machine 4 := unpackMachine4 11277253217
noncomputable def c3227tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c73ff0300c40ff0000c030f0cc3c03ff0
noncomputable def c3227tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0080ffd33ff403fd30fc40ff133fc4c3fd
noncomputable def c3227tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c3227tll c3227tlr
noncomputable def c3227tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f3cc0cf30f3cc0330ff3b3fce3003c33cecc03b30cecfc083302ccc083f020c03b33ce
noncomputable def c3227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c3227tl c3227tr
noncomputable def c3227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c3227t⟩
theorem c3227tll_closed : every (GhostNGram.checkLocal c3227M c3227S 2) c3227tll.values = true := by
  decide +kernel
theorem c3227tlr_closed : every (GhostNGram.checkLocal c3227M c3227S 2) c3227tlr.values = true := by
  decide +kernel
theorem c3227tl_closed : every (GhostNGram.checkLocal c3227M c3227S 2) c3227tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c3227tll c3227tlr (by decide +kernel) c3227tll_closed c3227tlr_closed
theorem c3227tr_closed : every (GhostNGram.checkLocal c3227M c3227S 2) c3227tr.values = true := by
  decide +kernel
theorem c3227t_closed : every (GhostNGram.checkLocal c3227M c3227S 2) c3227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c3227tl c3227tr (by decide +kernel) c3227tl_closed c3227tr_closed
noncomputable def c3227 : VerifiedNonhalting4 := ⟨c3227M,
  GhostNGram.check_neverHalts c3227M c3227S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3227t_closed)⟩
noncomputable def c3228M : Machine 4 := unpackMachine4 11277413217
noncomputable def c3228tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb4ac0000c08c630000302b18c0000c0a56300003020000000ca0400045a328100000000600000262d180000a00262a00000131695
noncomputable def c3228tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15404c5cde5690000b520154000120e5650000a27b4ac00524a80590131b3a000a98b5438002a62e92a2cac00524a8b2b0009546
noncomputable def c3228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c3228tl c3228tr
noncomputable def c3228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26298b40048000), (unpackWindows 9 3 5 0x5a562cad2b480594ac6b18c63180028000), c3228t⟩
theorem c3228tl_closed : every (GhostNGram.checkLocal c3228M c3228S 2) c3228tl.values = true := by
  decide +kernel
theorem c3228tr_closed : every (GhostNGram.checkLocal c3228M c3228S 2) c3228tr.values = true := by
  decide +kernel
theorem c3228t_closed : every (GhostNGram.checkLocal c3228M c3228S 2) c3228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c3228tl c3228tr (by decide +kernel) c3228tl_closed c3228tr_closed
noncomputable def c3228 : VerifiedNonhalting4 := ⟨c3228M,
  GhostNGram.check_neverHalts c3228M c3228S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3228t_closed)⟩
noncomputable def c3229M : Machine 4 := unpackMachine4 11277573217
noncomputable def c3229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf020fc43fd3008ff000c0cf00fc00f1
noncomputable def c3229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f00fc33f0f33338fcec0cf3f3
noncomputable def c3229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3229tl c3229tr
noncomputable def c3229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3229t⟩
theorem c3229tl_closed : every (GhostNGram.checkLocal c3229M c3229S 1) c3229tl.values = true := by
  decide +kernel
theorem c3229tr_closed : every (GhostNGram.checkLocal c3229M c3229S 1) c3229tr.values = true := by
  decide +kernel
theorem c3229t_closed : every (GhostNGram.checkLocal c3229M c3229S 1) c3229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3229tl c3229tr (by decide +kernel) c3229tl_closed c3229tr_closed
noncomputable def c3229 : VerifiedNonhalting4 := ⟨c3229M,
  GhostNGram.check_neverHalts c3229M c3229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3229t_closed)⟩
noncomputable def c3230M : Machine 4 := unpackMachine4 11278053217
noncomputable def c3230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc023c083f100f43fd0fc0ff000c00f033c00f1
noncomputable def c3230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f3f3c03f30fc0cf3333c38cce3f3b0f3
noncomputable def c3230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3230tl c3230tr
noncomputable def c3230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3230t⟩
theorem c3230tl_closed : every (GhostNGram.checkLocal c3230M c3230S 1) c3230tl.values = true := by
  decide +kernel
theorem c3230tr_closed : every (GhostNGram.checkLocal c3230M c3230S 1) c3230tr.values = true := by
  decide +kernel
theorem c3230t_closed : every (GhostNGram.checkLocal c3230M c3230S 1) c3230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3230tl c3230tr (by decide +kernel) c3230tl_closed c3230tr_closed
noncomputable def c3230 : VerifiedNonhalting4 := ⟨c3230M,
  GhostNGram.check_neverHalts c3230M c3230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3230t_closed)⟩
noncomputable def c3231M : Machine 4 := unpackMachine4 11278213217
noncomputable def c3231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x38c0e0ff4c023c08ff003c4cf000c00f00fc03f1
noncomputable def c3231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfcfcf00fcc3c333cccc0333338fcec0cf0f3
noncomputable def c3231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3231tl c3231tr
noncomputable def c3231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3231t⟩
theorem c3231tl_closed : every (GhostNGram.checkLocal c3231M c3231S 1) c3231tl.values = true := by
  decide +kernel
theorem c3231tr_closed : every (GhostNGram.checkLocal c3231M c3231S 1) c3231tr.values = true := by
  decide +kernel
theorem c3231t_closed : every (GhostNGram.checkLocal c3231M c3231S 1) c3231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3231tl c3231tr (by decide +kernel) c3231tl_closed c3231tr_closed
noncomputable def c3231 : VerifiedNonhalting4 := ⟨c3231M,
  GhostNGram.check_neverHalts c3231M c3231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3231t_closed)⟩
noncomputable def c3232M : Machine 4 := unpackMachine4 11278373217
noncomputable def c3232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c08c0e0ff40023008ff003c4cf000c00f00fc03f1
noncomputable def c3232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cf003f00fcc3f333c3cc0333338fcec0cf3f3
noncomputable def c3232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3232tl c3232tr
noncomputable def c3232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3232t⟩
theorem c3232tl_closed : every (GhostNGram.checkLocal c3232M c3232S 1) c3232tl.values = true := by
  decide +kernel
theorem c3232tr_closed : every (GhostNGram.checkLocal c3232M c3232S 1) c3232tr.values = true := by
  decide +kernel
theorem c3232t_closed : every (GhostNGram.checkLocal c3232M c3232S 1) c3232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3232tl c3232tr (by decide +kernel) c3232tl_closed c3232tr_closed
noncomputable def c3232 : VerifiedNonhalting4 := ⟨c3232M,
  GhostNGram.check_neverHalts c3232M c3232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3232t_closed)⟩
noncomputable def c3233M : Machine 4 := unpackMachine4 11278853217
noncomputable def c3233tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x27798000bd129ca0000e0800045a3281000004c5a540598131bb9394e0000a06773800028100000000600000262d180000a00262a00000003281
noncomputable def c3233tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15404c5cdcb3b80095460154000120e7750000a27000a98ba6a8b3b80149aabcee0000e08002800050e000a98b543af3b80149aa
noncomputable def c3233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3191831790466) c3233tl c3233tr
noncomputable def c3233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26298b40048000), (unpackWindows 10 3 5 0x2f3b96779de602ce7739ca7b9ca53940028000), c3233t⟩
theorem c3233tl_closed : every (GhostNGram.checkLocal c3233M c3233S 2) c3233tl.values = true := by
  decide +kernel
theorem c3233tr_closed : every (GhostNGram.checkLocal c3233M c3233S 2) c3233tr.values = true := by
  decide +kernel
theorem c3233t_closed : every (GhostNGram.checkLocal c3233M c3233S 2) c3233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3191831790466) c3233tl c3233tr (by decide +kernel) c3233tl_closed c3233tr_closed
noncomputable def c3233 : VerifiedNonhalting4 := ⟨c3233M,
  GhostNGram.check_neverHalts c3233M c3233S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3233t_closed)⟩
noncomputable def c3234M : Machine 4 := unpackMachine4 11279013217
noncomputable def c3234tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbcee0000e08e738000382b9ce0000e0a77380003820000000ca0400045a328100000000600000262d180000a00262a00000131695
noncomputable def c3234tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15404c5cde7798000bd20154000120e7750000a27bcee00526a80598131bba000a98b5438002a62e9aa2cee00526a8b3b8009546
noncomputable def c3234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c3234tl c3234tr
noncomputable def c3234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26298b40048000), (unpackWindows 9 3 5 0x5e772cef3bcc059cee7b9ce739c0028000), c3234t⟩
theorem c3234tl_closed : every (GhostNGram.checkLocal c3234M c3234S 2) c3234tl.values = true := by
  decide +kernel
theorem c3234tr_closed : every (GhostNGram.checkLocal c3234M c3234S 2) c3234tr.values = true := by
  decide +kernel
theorem c3234t_closed : every (GhostNGram.checkLocal c3234M c3234S 2) c3234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c3234tl c3234tr (by decide +kernel) c3234tl_closed c3234tr_closed
noncomputable def c3234 : VerifiedNonhalting4 := ⟨c3234M,
  GhostNGram.check_neverHalts c3234M c3234S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3234t_closed)⟩
noncomputable def c3235M : Machine 4 := unpackMachine4 11279653217
noncomputable def c3235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3230380fd0ff4c323fc00f100c0cf00fc03f1
noncomputable def c3235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cfcccf0f33338fcec0cf3f3
noncomputable def c3235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3235tl c3235tr
noncomputable def c3235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3235t⟩
theorem c3235tl_closed : every (GhostNGram.checkLocal c3235M c3235S 1) c3235tl.values = true := by
  decide +kernel
theorem c3235tr_closed : every (GhostNGram.checkLocal c3235M c3235S 1) c3235tr.values = true := by
  decide +kernel
theorem c3235t_closed : every (GhostNGram.checkLocal c3235M c3235S 1) c3235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3235tl c3235tr (by decide +kernel) c3235tl_closed c3235tr_closed
noncomputable def c3235 : VerifiedNonhalting4 := ⟨c3235M,
  GhostNGram.check_neverHalts c3235M c3235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3235t_closed)⟩
noncomputable def c3236M : Machine 4 := unpackMachine4 11279813217
noncomputable def c3236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f23038f3200c8c3203c80f10fc43f000c0cf03fc03fd
noncomputable def c3236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3c30f003f00fcc3f333c3ccfce0338ccec0cf3f3
noncomputable def c3236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3236tl c3236tr
noncomputable def c3236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3236t⟩
theorem c3236tl_closed : every (GhostNGram.checkLocal c3236M c3236S 1) c3236tl.values = true := by
  decide +kernel
theorem c3236tr_closed : every (GhostNGram.checkLocal c3236M c3236S 1) c3236tr.values = true := by
  decide +kernel
theorem c3236t_closed : every (GhostNGram.checkLocal c3236M c3236S 1) c3236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3236tl c3236tr (by decide +kernel) c3236tl_closed c3236tr_closed
noncomputable def c3236 : VerifiedNonhalting4 := ⟨c3236M,
  GhostNGram.check_neverHalts c3236M c3236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3236t_closed)⟩
noncomputable def c3237M : Machine 4 := unpackMachine4 11279973217
noncomputable def c3237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038f0e30c83323cc80f10fc43f000c0cf03fc03fd
noncomputable def c3237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f00fcc3c0cf03cf0f33f3b033cccf3f3
noncomputable def c3237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3237tl c3237tr
noncomputable def c3237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3237t⟩
theorem c3237tl_closed : every (GhostNGram.checkLocal c3237M c3237S 1) c3237tl.values = true := by
  decide +kernel
theorem c3237tr_closed : every (GhostNGram.checkLocal c3237M c3237S 1) c3237tr.values = true := by
  decide +kernel
theorem c3237t_closed : every (GhostNGram.checkLocal c3237M c3237S 1) c3237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3237tl c3237tr (by decide +kernel) c3237tl_closed c3237tr_closed
noncomputable def c3237 : VerifiedNonhalting4 := ⟨c3237M,
  GhostNGram.check_neverHalts c3237M c3237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3237t_closed)⟩
noncomputable def c3238M : Machine 4 := unpackMachine4 15116933257
noncomputable def c3238tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xaa9ddb94540000000ca04aa98007454000b16e6aa0002ddb9aa82aa716e5150aa9ddb16a02aa6005da8000066af180000000006000001eaf1802aa716c5a800028007aa8
noncomputable def c3238tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5500f59bf0154dcd66fc002e6af50e000a00014380029eaf50e01540000e0c05502edccd54d0d8b63955340000b9d000003d5e5400037357950154d8b733553402ed8e5
noncomputable def c3238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90059393) c3238tl c3238tr
noncomputable def c3238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x5db98b72005db9a80f5bb6316c73579eaf05dad8b40038000), (unpackWindows 4 3 5 0x2aa602a80028000), c3238t⟩
theorem c3238tl_closed : every (GhostNGram.checkLocal c3238M c3238S 2) c3238tl.values = true := by
  decide +kernel
theorem c3238tr_closed : every (GhostNGram.checkLocal c3238M c3238S 2) c3238tr.values = true := by
  decide +kernel
theorem c3238t_closed : every (GhostNGram.checkLocal c3238M c3238S 2) c3238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90059393) c3238tl c3238tr (by decide +kernel) c3238tl_closed c3238tr_closed
noncomputable def c3238 : VerifiedNonhalting4 := ⟨c3238M,
  GhostNGram.check_neverHalts c3238M c3238S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3238t_closed)⟩
noncomputable def c3239M : Machine 4 := unpackMachine4 15116933277
noncomputable def c3239tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1479485945e3450d3c00e164a0a5cf0038592829e52165178d000050001d9280000000000c00f29d000003000000076510c0143520001d928
noncomputable def c3239tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x52970e16513d0000001d94454529700764f2179434385944f400000000c50114a5c00072190a5c80001d9687943400034a1000006510c501
noncomputable def c3239tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1419580300892) c3239tll c3239tlr
noncomputable def c3239trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1434f0001ca662972000006878529e0e1654467947838595119435200000a0e34f28000385d573ca0000e175000140000283800051d944a0e
noncomputable def c3239trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x51e5000e1359c014a0076574729e5000e1359cd3ca00001d1f0052800001c0cd48a000007035c86800001c0d73ca00001d1f
noncomputable def c3239tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 182308476930662) c3239trl c3239trr
noncomputable def c3239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 533318981799753) c3239tl c3239tr
noncomputable def c3239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0xe10e16401d91d94400070000c0000), (unpackWindows 15 3 6 0x1e51e14a78529751e50a79450d48a5cf50d3de50d5cf28d3ca00528a5c8000140000), c3239t⟩
theorem c3239tll_closed : every (GhostNGram.checkLocal c3239M c3239S 2) c3239tll.values = true := by
  decide +kernel
theorem c3239tlr_closed : every (GhostNGram.checkLocal c3239M c3239S 2) c3239tlr.values = true := by
  decide +kernel
theorem c3239tl_closed : every (GhostNGram.checkLocal c3239M c3239S 2) c3239tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1419580300892) c3239tll c3239tlr (by decide +kernel) c3239tll_closed c3239tlr_closed
theorem c3239trl_closed : every (GhostNGram.checkLocal c3239M c3239S 2) c3239trl.values = true := by
  decide +kernel
theorem c3239trr_closed : every (GhostNGram.checkLocal c3239M c3239S 2) c3239trr.values = true := by
  decide +kernel
theorem c3239tr_closed : every (GhostNGram.checkLocal c3239M c3239S 2) c3239tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 182308476930662) c3239trl c3239trr (by decide +kernel) c3239trl_closed c3239trr_closed
theorem c3239t_closed : every (GhostNGram.checkLocal c3239M c3239S 2) c3239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 533318981799753) c3239tl c3239tr (by decide +kernel) c3239tl_closed c3239tr_closed
noncomputable def c3239 : VerifiedNonhalting4 := ⟨c3239M,
  GhostNGram.check_neverHalts c3239M c3239S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3239t_closed)⟩
noncomputable def c3240M : Machine 4 := unpackMachine4 15116933357
noncomputable def c3240tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc03d003c40ff1ccf3330cccf3333fccccc33300ccf0303cf0000c030f003fc33f0c
noncomputable def c3240tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff333fcc3ff33ccccc3330cccc0ff0ff383c0e0cf3803fd30cf4cf3d0c038c033
noncomputable def c3240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52285) c3240tl c3240tr
noncomputable def c3240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c3240t⟩
theorem c3240tl_closed : every (GhostNGram.checkLocal c3240M c3240S 2) c3240tl.values = true := by
  decide +kernel
theorem c3240tr_closed : every (GhostNGram.checkLocal c3240M c3240S 2) c3240tr.values = true := by
  decide +kernel
theorem c3240t_closed : every (GhostNGram.checkLocal c3240M c3240S 2) c3240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52285) c3240tl c3240tr (by decide +kernel) c3240tl_closed c3240tr_closed
noncomputable def c3240 : VerifiedNonhalting4 := ⟨c3240M,
  GhostNGram.check_neverHalts c3240M c3240S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3240t_closed)⟩
noncomputable def c3241M : Machine 4 := unpackMachine4 15116933457
noncomputable def c3241t : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x15403d66fc0029eaf50e01540000e0d53680008dd54d20002e7553680008c5000a000143800055e32812aa6001d3500000003281000a001eaa0000000018000007abc600aa980176a42aa60045ad000000f5795
noncomputable def c3241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ea7abc0038000), (unpackWindows 4 3 5 0x2aa602a80028000), c3241t⟩
theorem c3241t_closed : every (GhostNGram.checkLocal c3241M c3241S 2) c3241t.values = true := by
  decide +kernel
noncomputable def c3241 : VerifiedNonhalting4 := ⟨c3241M,
  GhostNGram.check_neverHalts c3241M c3241S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3241t_closed)⟩
noncomputable def c3242M : Machine 4 := unpackMachine4 15116933577
noncomputable def c3242tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b5500799e82ab401e67a0b5500799e82aa2001d33005500799e8555401e67a2aa8800048c569a0002e735a68000180000000006015a68000180000079bc60000280079a8
noncomputable def c3242tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2ab4000f2d6aad0003cb52d6a3cceaa555a8f33aa9ad6a3cceaa405a8f33aa92aaa3cceaa400000f37950000000ca040004de3281000a3cceaa6aaa8f33aa9
noncomputable def c3242tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2932657854952) c3242tll c3242tlr
noncomputable def c3242trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5500e9d46016a01e55395550009d46aab4005f4d8b550009d46ad540027518002800050e000a79bd4395550f33ae901543cceba4b550f33ae9ad543cceba4aad0017d36
noncomputable def c3242trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5554000e39eb5500038e7015403ce2fd5ad00006df2d54000e39c0550000383aab40001a9d55a807954eaaaa01e5538b5a807954ead6a01e5538aad00076a7
noncomputable def c3242tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732963509582) c3242trl c3242trr
noncomputable def c3242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1489548360885) c3242tl c3242tr
noncomputable def c3242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x3c80f33cde001c0018000), (unpackWindows 15 3 5 0xad6aaad155aad6aaad4b5ad5552aaa02d6b552aaa2d5402a80028000), c3242t⟩
theorem c3242tll_closed : every (GhostNGram.checkLocal c3242M c3242S 2) c3242tll.values = true := by
  decide +kernel
theorem c3242tlr_closed : every (GhostNGram.checkLocal c3242M c3242S 2) c3242tlr.values = true := by
  decide +kernel
theorem c3242tl_closed : every (GhostNGram.checkLocal c3242M c3242S 2) c3242tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2932657854952) c3242tll c3242tlr (by decide +kernel) c3242tll_closed c3242tlr_closed
theorem c3242trl_closed : every (GhostNGram.checkLocal c3242M c3242S 2) c3242trl.values = true := by
  decide +kernel
theorem c3242trr_closed : every (GhostNGram.checkLocal c3242M c3242S 2) c3242trr.values = true := by
  decide +kernel
theorem c3242tr_closed : every (GhostNGram.checkLocal c3242M c3242S 2) c3242tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732963509582) c3242trl c3242trr (by decide +kernel) c3242trl_closed c3242trr_closed
theorem c3242t_closed : every (GhostNGram.checkLocal c3242M c3242S 2) c3242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1489548360885) c3242tl c3242tr (by decide +kernel) c3242tl_closed c3242tr_closed
noncomputable def c3242 : VerifiedNonhalting4 := ⟨c3242M,
  GhostNGram.check_neverHalts c3242M c3242S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3242t_closed)⟩
noncomputable def c3243M : Machine 4 := unpackMachine4 16396933237
noncomputable def c3243tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc0cff0f3fc00ff0000c030f0cc3c30ff0
noncomputable def c3243tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033300cc30333000c3ffc3fff00003000cc
noncomputable def c3243tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c3243tlll c3243tllr
noncomputable def c3243tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff30cfccf3f300fccc0f30c3ccf0f330fcc
noncomputable def c3243tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fc70ff133fc700f13ff33ffcc003c40ff1
noncomputable def c3243tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212940) c3243tlrl c3243tlrr
noncomputable def c3243tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 972) c3243tll c3243tlr
noncomputable def c3243trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff403fdc0ff7303dcffc4fff1fffc730fd
noncomputable def c3243trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fff43ffdcfff4cffdccff40ffdc3ff7cffd
noncomputable def c3243trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c3243trll c3243trlr
noncomputable def c3243trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3fffc3ff33fffc0ff300ccc0ff30ffcffce0ff3b3fce3cf38300e0cf3b33cefcf3bffce
noncomputable def c3243tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262141) c3243trl c3243trr
noncomputable def c3243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c3243tl c3243tr
noncomputable def c3243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3243t⟩
theorem c3243tlll_closed : every (GhostNGram.checkLocal c3243M c3243S 2) c3243tlll.values = true := by
  decide +kernel
theorem c3243tllr_closed : every (GhostNGram.checkLocal c3243M c3243S 2) c3243tllr.values = true := by
  decide +kernel
theorem c3243tll_closed : every (GhostNGram.checkLocal c3243M c3243S 2) c3243tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c3243tlll c3243tllr (by decide +kernel) c3243tlll_closed c3243tllr_closed
theorem c3243tlrl_closed : every (GhostNGram.checkLocal c3243M c3243S 2) c3243tlrl.values = true := by
  decide +kernel
theorem c3243tlrr_closed : every (GhostNGram.checkLocal c3243M c3243S 2) c3243tlrr.values = true := by
  decide +kernel
theorem c3243tlr_closed : every (GhostNGram.checkLocal c3243M c3243S 2) c3243tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212940) c3243tlrl c3243tlrr (by decide +kernel) c3243tlrl_closed c3243tlrr_closed
theorem c3243tl_closed : every (GhostNGram.checkLocal c3243M c3243S 2) c3243tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 972) c3243tll c3243tlr (by decide +kernel) c3243tll_closed c3243tlr_closed
theorem c3243trll_closed : every (GhostNGram.checkLocal c3243M c3243S 2) c3243trll.values = true := by
  decide +kernel
theorem c3243trlr_closed : every (GhostNGram.checkLocal c3243M c3243S 2) c3243trlr.values = true := by
  decide +kernel
theorem c3243trl_closed : every (GhostNGram.checkLocal c3243M c3243S 2) c3243trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c3243trll c3243trlr (by decide +kernel) c3243trll_closed c3243trlr_closed
theorem c3243trr_closed : every (GhostNGram.checkLocal c3243M c3243S 2) c3243trr.values = true := by
  decide +kernel
theorem c3243tr_closed : every (GhostNGram.checkLocal c3243M c3243S 2) c3243tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262141) c3243trl c3243trr (by decide +kernel) c3243trl_closed c3243trr_closed
theorem c3243t_closed : every (GhostNGram.checkLocal c3243M c3243S 2) c3243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c3243tl c3243tr (by decide +kernel) c3243tl_closed c3243tr_closed
noncomputable def c3243 : VerifiedNonhalting4 := ⟨c3243M,
  GhostNGram.check_neverHalts c3243M c3243S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3243t_closed)⟩
noncomputable def c3244M : Machine 4 := unpackMachine4 16396933337
noncomputable def c3244tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0f7333d003c4c3cc33f300ff13033003f003fc03f30000c033300c3c0cccc
noncomputable def c3244tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ffccfff303fc3fce300ccccff0c03b33fdcfff73cfdcc3f40cfd00ff433ce
noncomputable def c3244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212797) c3244tl c3244tr
noncomputable def c3244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c3244t⟩
theorem c3244tl_closed : every (GhostNGram.checkLocal c3244M c3244S 2) c3244tl.values = true := by
  decide +kernel
theorem c3244tr_closed : every (GhostNGram.checkLocal c3244M c3244S 2) c3244tr.values = true := by
  decide +kernel
theorem c3244t_closed : every (GhostNGram.checkLocal c3244M c3244S 2) c3244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212797) c3244tl c3244tr (by decide +kernel) c3244tl_closed c3244tr_closed
noncomputable def c3244 : VerifiedNonhalting4 := ⟨c3244M,
  GhostNGram.check_neverHalts c3244M c3244S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3244t_closed)⟩
noncomputable def c3245M : Machine 4 := unpackMachine4 16396933397
noncomputable def c3245tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15d69d2fbe8575af4befa005500e9f54015497a7d500554de9f5400009f660500004fd981400000000600000660718000007bcc6000028007ba8
noncomputable def c3245tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaaa80074dd2aaa74bd374aaecdf79b52aba9f65b04aaecfd96c10001798ca0400000f79950154fbcfdd000000032810001038ca04aaea5f79b5
noncomputable def c3245tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1500787440616) c3245tll c3245tlr
noncomputable def c3245trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7b303830155ecc3a7d5d6bd3ed66575b79fb5980550000383000a7bcd438002bef350e2aab79bd374002800050e000b981d4395d69d3ed66
noncomputable def c3245trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xeb74fbcdfefadd25e97fbeb7537a5fefadd1ef37fb015497deb3c0554df7acf000af4fb2ac002de7ecab015403deb3fadd00e97fb
noncomputable def c3245tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 701754539) c3245trl c3245trr
noncomputable def c3245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733027169501) c3245tl c3245tr
noncomputable def c3245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 5 0xbcfcf4f8e9f4fd94fb337dd2fb80f77de67bcfd985e6f7a5e74be6f4a5e901d3981c0038000), (unpackWindows 5 3 5 0x155d575a02a80028000), c3245t⟩
theorem c3245tll_closed : every (GhostNGram.checkLocal c3245M c3245S 2) c3245tll.values = true := by
  decide +kernel
theorem c3245tlr_closed : every (GhostNGram.checkLocal c3245M c3245S 2) c3245tlr.values = true := by
  decide +kernel
theorem c3245tl_closed : every (GhostNGram.checkLocal c3245M c3245S 2) c3245tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1500787440616) c3245tll c3245tlr (by decide +kernel) c3245tll_closed c3245tlr_closed
theorem c3245trl_closed : every (GhostNGram.checkLocal c3245M c3245S 2) c3245trl.values = true := by
  decide +kernel
theorem c3245trr_closed : every (GhostNGram.checkLocal c3245M c3245S 2) c3245trr.values = true := by
  decide +kernel
theorem c3245tr_closed : every (GhostNGram.checkLocal c3245M c3245S 2) c3245tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 701754539) c3245trl c3245trr (by decide +kernel) c3245trl_closed c3245trr_closed
theorem c3245t_closed : every (GhostNGram.checkLocal c3245M c3245S 2) c3245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733027169501) c3245tl c3245tr (by decide +kernel) c3245tl_closed c3245tr_closed
noncomputable def c3245 : VerifiedNonhalting4 := ⟨c3245M,
  GhostNGram.check_neverHalts c3245M c3245S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3245t_closed)⟩
noncomputable def c3246M : Machine 4 := unpackMachine4 16396933437
noncomputable def c3246tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03cfc0f03ff0cffc3303c0c3c330f0000c0f030fc0c00ff0
noncomputable def c3246tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3fc33ff033fcccff0f3fcfc3f003fc0c3f330fc3c3f0c3fc
noncomputable def c3246tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49404) c3246tll c3246tlr
noncomputable def c3246trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fd30ff730fd3c3f7f0fd03fc7303d3fff3fffc003c430fd
noncomputable def c3246trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffcc033303fcc3ff0c03833ce03ff4cffdcfff43fce
noncomputable def c3246tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209917) c3246trl c3246trr
noncomputable def c3246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212988) c3246tl c3246tr
noncomputable def c3246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c3246t⟩
theorem c3246tll_closed : every (GhostNGram.checkLocal c3246M c3246S 2) c3246tll.values = true := by
  decide +kernel
theorem c3246tlr_closed : every (GhostNGram.checkLocal c3246M c3246S 2) c3246tlr.values = true := by
  decide +kernel
theorem c3246tl_closed : every (GhostNGram.checkLocal c3246M c3246S 2) c3246tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49404) c3246tll c3246tlr (by decide +kernel) c3246tll_closed c3246tlr_closed
theorem c3246trl_closed : every (GhostNGram.checkLocal c3246M c3246S 2) c3246trl.values = true := by
  decide +kernel
theorem c3246trr_closed : every (GhostNGram.checkLocal c3246M c3246S 2) c3246trr.values = true := by
  decide +kernel
theorem c3246tr_closed : every (GhostNGram.checkLocal c3246M c3246S 2) c3246tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209917) c3246trl c3246trr (by decide +kernel) c3246trl_closed c3246trr_closed
theorem c3246t_closed : every (GhostNGram.checkLocal c3246M c3246S 2) c3246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212988) c3246tl c3246tr (by decide +kernel) c3246tl_closed c3246tr_closed
noncomputable def c3246 : VerifiedNonhalting4 := ⟨c3246M,
  GhostNGram.check_neverHalts c3246M c3246S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3246t_closed)⟩
noncomputable def c3247M : Machine 4 := unpackMachine4 16396933457
noncomputable def c3247tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3f400f103fc7303d303f0c3fc000c030f003fc0cffc
noncomputable def c3247tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff300ccc0ff30ffc33ceccff73ffd0c0383fce
noncomputable def c3247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c3247tl c3247tr
noncomputable def c3247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3247t⟩
theorem c3247tl_closed : every (GhostNGram.checkLocal c3247M c3247S 2) c3247tl.values = true := by
  decide +kernel
theorem c3247tr_closed : every (GhostNGram.checkLocal c3247M c3247S 2) c3247tr.values = true := by
  decide +kernel
theorem c3247t_closed : every (GhostNGram.checkLocal c3247M c3247S 2) c3247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c3247tl c3247tr (by decide +kernel) c3247tl_closed c3247tr_closed
noncomputable def c3247 : VerifiedNonhalting4 := ⟨c3247M,
  GhostNGram.check_neverHalts c3247M c3247S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3247t_closed)⟩
noncomputable def c3248M : Machine 4 := unpackMachine4 16396933537
noncomputable def c3248tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff1cc0f4c3fc33ff000f103fc03ff0000c030f00cfc0c0fc
noncomputable def c3248tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3ff33ffc3fce300ccc0ffcfff4300e00ff733fd03ff433ce
noncomputable def c3248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c3248tl c3248tr
noncomputable def c3248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3248t⟩
theorem c3248tl_closed : every (GhostNGram.checkLocal c3248M c3248S 2) c3248tl.values = true := by
  decide +kernel
theorem c3248tr_closed : every (GhostNGram.checkLocal c3248M c3248S 2) c3248tr.values = true := by
  decide +kernel
theorem c3248t_closed : every (GhostNGram.checkLocal c3248M c3248S 2) c3248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c3248tl c3248tr (by decide +kernel) c3248tl_closed c3248tr_closed
noncomputable def c3248 : VerifiedNonhalting4 := ⟨c3248M,
  GhostNGram.check_neverHalts c3248M c3248S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3248t_closed)⟩
noncomputable def c3249M : Machine 4 := unpackMachine4 16396933597
noncomputable def c3249tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3f403fd003c40ff1cc0f4c3fc03ff00ff0000c030f0303f0cffc
noncomputable def c3249tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3ff33ffc0ff30ffccc0ff0ff38c033cfff4300e0cf3833f3
noncomputable def c3249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209917) c3249tl c3249tr
noncomputable def c3249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3249t⟩
theorem c3249tl_closed : every (GhostNGram.checkLocal c3249M c3249S 2) c3249tl.values = true := by
  decide +kernel
theorem c3249tr_closed : every (GhostNGram.checkLocal c3249M c3249S 2) c3249tr.values = true := by
  decide +kernel
theorem c3249t_closed : every (GhostNGram.checkLocal c3249M c3249S 2) c3249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209917) c3249tl c3249tr (by decide +kernel) c3249tl_closed c3249tr_closed
noncomputable def c3249 : VerifiedNonhalting4 := ⟨c3249M,
  GhostNGram.check_neverHalts c3249M c3249S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3249t_closed)⟩
noncomputable def c3250M : Machine 4 := unpackMachine4 17677253217
noncomputable def c3250tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffd33ff403fd003c40ff130ff43ff0cffc330f0000c030f003fc0c031
noncomputable def c3250tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ffccfff300ccc03f303ff33ce0ff3b30ce0c03b300e0cf3b3fce
noncomputable def c3250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c3250tl c3250tr
noncomputable def c3250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c3250t⟩
theorem c3250tl_closed : every (GhostNGram.checkLocal c3250M c3250S 2) c3250tl.values = true := by
  decide +kernel
theorem c3250tr_closed : every (GhostNGram.checkLocal c3250M c3250S 2) c3250tr.values = true := by
  decide +kernel
theorem c3250t_closed : every (GhostNGram.checkLocal c3250M c3250S 2) c3250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c3250tl c3250tr (by decide +kernel) c3250tl_closed c3250tr_closed
noncomputable def c3250 : VerifiedNonhalting4 := ⟨c3250M,
  GhostNGram.check_neverHalts c3250M c3250S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3250t_closed)⟩
noncomputable def c3251M : Machine 4 := unpackMachine4 17677413217
noncomputable def c3251t : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x15404c5edc055000048353d4000269c002a62d50e7aa60000c08002800050e2a9e002551a6630000302000004c5a54c6300003020000000ca040000000180000098b460000280098a80001168ca055330000302
noncomputable def c3251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26298b40048000), (unpackWindows 9 3 5 0x3d532a9ea7a80552a66998c63180028000), c3251t⟩
theorem c3251t_closed : every (GhostNGram.checkLocal c3251M c3251S 2) c3251t.values = true := by
  decide +kernel
noncomputable def c3251 : VerifiedNonhalting4 := ⟨c3251M,
  GhostNGram.check_neverHalts c3251M c3251S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3251t_closed)⟩
noncomputable def c3252M : Machine 4 := unpackMachine4 17677573217
noncomputable def c3252tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff4cffd03fc403fd30ff43ff0cffc330f0000c030f003fc000f1
noncomputable def c3252tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ffccfff300ccc03f303ff33ce0ff3b30ce0c03b300e0cf3b3fce
noncomputable def c3252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c3252tl c3252tr
noncomputable def c3252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c3252t⟩
theorem c3252tl_closed : every (GhostNGram.checkLocal c3252M c3252S 2) c3252tl.values = true := by
  decide +kernel
theorem c3252tr_closed : every (GhostNGram.checkLocal c3252M c3252S 2) c3252tr.values = true := by
  decide +kernel
theorem c3252t_closed : every (GhostNGram.checkLocal c3252M c3252S 2) c3252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c3252tl c3252tr (by decide +kernel) c3252tl_closed c3252tr_closed
noncomputable def c3252 : VerifiedNonhalting4 := ⟨c3252M,
  GhostNGram.check_neverHalts c3252M c3252S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3252t_closed)⟩
noncomputable def c3253M : Machine 4 := unpackMachine4 17678053217
noncomputable def c3253tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffd33ff403fd03fc4c03d30ff43ff0cffc330f0000c030f003fc000f1
noncomputable def c3253tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ffccfff300ccc03f303ff33ce0ff3b30ce0c03b300e0cf3b3fce
noncomputable def c3253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c3253tl c3253tr
noncomputable def c3253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c3253t⟩
theorem c3253tl_closed : every (GhostNGram.checkLocal c3253M c3253S 2) c3253tl.values = true := by
  decide +kernel
theorem c3253tr_closed : every (GhostNGram.checkLocal c3253M c3253S 2) c3253tr.values = true := by
  decide +kernel
theorem c3253t_closed : every (GhostNGram.checkLocal c3253M c3253S 2) c3253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c3253tl c3253tr (by decide +kernel) c3253tl_closed c3253tr_closed
noncomputable def c3253 : VerifiedNonhalting4 := ⟨c3253M,
  GhostNGram.check_neverHalts c3253M c3253S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3253t_closed)⟩
noncomputable def c3254M : Machine 4 := unpackMachine4 17678213217
noncomputable def c3254tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2aab8000302ad6a08ceaa5eab800030253ea08ceaa400001336952a9e08ceaa5f5a8233aa90000000ca05f5500119e0ad54004678000280099a800000000600000266d18053d400467800004da3281
noncomputable def c3254tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2b550000bc7015404cdeddf550000bc7aab0000226c05500004837ab0000226d4f50000ba77d54001b17ab5a801154e53d4001b1794fa801154e000a99b5438aa7800954e7d6a004553ab550006c5e
noncomputable def c3254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c3254tl c3254tr
noncomputable def c3254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x133002299b40048000), (unpackWindows 10 3 5 0x2b5abeb553ea553eb553eaa53d402a80028000), c3254t⟩
theorem c3254tl_closed : every (GhostNGram.checkLocal c3254M c3254S 2) c3254tl.values = true := by
  decide +kernel
theorem c3254tr_closed : every (GhostNGram.checkLocal c3254M c3254S 2) c3254tr.values = true := by
  decide +kernel
theorem c3254t_closed : every (GhostNGram.checkLocal c3254M c3254S 2) c3254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c3254tl c3254tr (by decide +kernel) c3254tl_closed c3254tr_closed
noncomputable def c3254 : VerifiedNonhalting4 := ⟨c3254M,
  GhostNGram.check_neverHalts c3254M c3254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3254t_closed)⟩
noncomputable def c3255M : Machine 4 := unpackMachine4 17678373217
noncomputable def c3255tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff4cffd03fc403fd30ff43ff0cffc330f0000c030f003fc000f1
noncomputable def c3255tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ffccfff300ccc03f303ff33ce0ff3b30ce0c03b300e0cf3b3fce
noncomputable def c3255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c3255tl c3255tr
noncomputable def c3255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c3255t⟩
theorem c3255tl_closed : every (GhostNGram.checkLocal c3255M c3255S 2) c3255tl.values = true := by
  decide +kernel
theorem c3255tr_closed : every (GhostNGram.checkLocal c3255M c3255S 2) c3255tr.values = true := by
  decide +kernel
theorem c3255t_closed : every (GhostNGram.checkLocal c3255M c3255S 2) c3255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c3255tl c3255tr (by decide +kernel) c3255tl_closed c3255tr_closed
noncomputable def c3255 : VerifiedNonhalting4 := ⟨c3255M,
  GhostNGram.check_neverHalts c3255M c3255S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3255t_closed)⟩
noncomputable def c3256M : Machine 4 := unpackMachine4 17678853217
noncomputable def c3256tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff4cffd00ff400f103fc4c3fd3c0c43ff0cffc330f0000c030f003fc3f031
noncomputable def c3256tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3ff33ffcc03fcff38c033303fc33ceccf3b300efc0c8300ecc3383fce
noncomputable def c3256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c3256tl c3256tr
noncomputable def c3256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c3256t⟩
theorem c3256tl_closed : every (GhostNGram.checkLocal c3256M c3256S 2) c3256tl.values = true := by
  decide +kernel
theorem c3256tr_closed : every (GhostNGram.checkLocal c3256M c3256S 2) c3256tr.values = true := by
  decide +kernel
theorem c3256t_closed : every (GhostNGram.checkLocal c3256M c3256S 2) c3256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c3256tl c3256tr (by decide +kernel) c3256tl_closed c3256tr_closed
noncomputable def c3256 : VerifiedNonhalting4 := ⟨c3256M,
  GhostNGram.check_neverHalts c3256M c3256S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3256t_closed)⟩
noncomputable def c3257M : Machine 4 := unpackMachine4 17679013217
noncomputable def c3257tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcffdcc0c8c3fd03fc403fd03ff43ff0cffc330f0000c030f003fc000f1
noncomputable def c3257tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3ff33ffcc03fcff38c033303fc33ceccf3b300efc0c8300ecc3383fce
noncomputable def c3257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c3257tl c3257tr
noncomputable def c3257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c3257t⟩
theorem c3257tl_closed : every (GhostNGram.checkLocal c3257M c3257S 2) c3257tl.values = true := by
  decide +kernel
theorem c3257tr_closed : every (GhostNGram.checkLocal c3257M c3257S 2) c3257tr.values = true := by
  decide +kernel
theorem c3257t_closed : every (GhostNGram.checkLocal c3257M c3257S 2) c3257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c3257tl c3257tr (by decide +kernel) c3257tl_closed c3257tr_closed
noncomputable def c3257 : VerifiedNonhalting4 := ⟨c3257M,
  GhostNGram.check_neverHalts c3257M c3257S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3257t_closed)⟩
noncomputable def c3258M : Machine 4 := unpackMachine4 17679653217
noncomputable def c3258tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ff40ffd303f400f103fc403fd0ffc333f003fc330f0000c030f00cfc33ff0
noncomputable def c3258tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3ff33ffcc03fcff38c033303fc33ceccf3b300ecc0c8300ecc3383fce
noncomputable def c3258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c3258tl c3258tr
noncomputable def c3258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c3258t⟩
theorem c3258tl_closed : every (GhostNGram.checkLocal c3258M c3258S 2) c3258tl.values = true := by
  decide +kernel
theorem c3258tr_closed : every (GhostNGram.checkLocal c3258M c3258S 2) c3258tr.values = true := by
  decide +kernel
theorem c3258t_closed : every (GhostNGram.checkLocal c3258M c3258S 2) c3258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c3258tl c3258tr (by decide +kernel) c3258tl_closed c3258tr_closed
noncomputable def c3258 : VerifiedNonhalting4 := ⟨c3258M,
  GhostNGram.check_neverHalts c3258M c3258S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3258t_closed)⟩
noncomputable def c3259M : Machine 4 := unpackMachine4 17679813217
noncomputable def c3259tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2800050e000a99b54395688000382b5a20000e09eaa80003820000000ca040004da328100000000600000266d180000a00266a00000133695
noncomputable def c3259tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15404cdedd56b000089fb5ac000227d4f50000aa753d4001ed58055000048355ac001ed1ad6b0007b462a9e0025539eab000089f
noncomputable def c3259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2107486796614) c3259tl c3259tr
noncomputable def c3259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26699b40048000), (unpackWindows 8 3 5 0xb5acab59eab154f53d402a80028000), c3259t⟩
theorem c3259tl_closed : every (GhostNGram.checkLocal c3259M c3259S 2) c3259tl.values = true := by
  decide +kernel
theorem c3259tr_closed : every (GhostNGram.checkLocal c3259M c3259S 2) c3259tr.values = true := by
  decide +kernel
theorem c3259t_closed : every (GhostNGram.checkLocal c3259M c3259S 2) c3259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2107486796614) c3259tl c3259tr (by decide +kernel) c3259tl_closed c3259tr_closed
noncomputable def c3259 : VerifiedNonhalting4 := ⟨c3259M,
  GhostNGram.check_neverHalts c3259M c3259S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3259t_closed)⟩
noncomputable def c3260M : Machine 4 := unpackMachine4 17679973217
noncomputable def c3260tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff4cffd03fc403fd30ff43ff0cffc330f0000c030f003fc000f1
noncomputable def c3260tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ffccfff300ccc03f303ff33ce0ff3b30ce0c03b300e0cf3b3fce
noncomputable def c3260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c3260tl c3260tr
noncomputable def c3260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c3260t⟩
theorem c3260tl_closed : every (GhostNGram.checkLocal c3260M c3260S 2) c3260tl.values = true := by
  decide +kernel
theorem c3260tr_closed : every (GhostNGram.checkLocal c3260M c3260S 2) c3260tr.values = true := by
  decide +kernel
theorem c3260t_closed : every (GhostNGram.checkLocal c3260M c3260S 2) c3260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c3260tl c3260tr (by decide +kernel) c3260tl_closed c3260tr_closed
noncomputable def c3260 : VerifiedNonhalting4 := ⟨c3260M,
  GhostNGram.check_neverHalts c3260M c3260S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3260t_closed)⟩
noncomputable def c3261M : Machine 4 := unpackMachine4 18956933377
noncomputable def c3261tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xac5753b679b4400005cb6799a02a22b3b679b445c5753b679b4400005000079a000000000001800000001e6f180000009e66f180000053b6799a0
noncomputable def c3261tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x8ae2b6cf2d9e88ae2b000ed9e85d62b000ed9e801511000ed9e85c57500007b545c575cb679b44ac575cb679b442a22b00007b54ac57500007b54
noncomputable def c3261tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 741258933279556) c3261tlll c3261tllr
noncomputable def c3261tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x445719e5b3cad000006cf337954457101db3cad8aeb101db3cad00000ccde3281015116cf2d9e80000000003281000003cde328100000000f3795
noncomputable def c3261tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x8ae2b000f6d5601511000f6d2e015116cf36d2e0000501e6f40e000a801db3cc5000a89e5b3cc5000050000040e000059e66f40e
noncomputable def c3261tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2443877702909101) c3261tlrl c3261tlrr
noncomputable def c3261tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1642856883345896) c3261tll c3261tlr
noncomputable def c3261trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x8ae2b00007ab72a22b00000a9f5c57500000a9fac57500000a9f44575000003838ae2b6cf36d565d62b6cf36d56000a8000003838aeb500000383
noncomputable def c3261trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x8aeb1000ed5cf000a86cf338bf01511000075cf44571000ed5cf5d62bcb679ab78ae2b3b679ab75d62b3b679ab78ae2bcb679ab7000a8000f38bf
noncomputable def c3261trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1642855055522487) c3261trll c3261trlr
noncomputable def c3261trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x2a23a3b6796db2a23a000076db5c57a3b6796dbac57a3b6796db5c57a000076db8aeb16cf2d5cf015113b6795cf01511cb6795cfac57a000076db
noncomputable def c3261trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xac5759e5b38e72a22b9e5b38e75c5759e5b38e75c57501db38e7ac57acb6796db2a23acb6796db2a22b01db38e7ac57501db38e7
noncomputable def c3261trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1624506072798939) c3261trrl c3261trrr
noncomputable def c3261tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1202253368317391) c3261trl c3261trr
noncomputable def c3261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1642855056502102) c3261tl c3261tr
noncomputable def c3261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 4 5 0xcb6793b6796cf339e5b301db3000f39e66f01e6f6cf2d000ed0000700000), (unpackWindows 11 4 5 0xac5755c5758aeb144571015115d62b8ae2b2a22b000a80000500000), c3261t⟩
theorem c3261tlll_closed : every (GhostNGram.checkLocal c3261M c3261S 3) c3261tlll.values = true := by
  decide +kernel
theorem c3261tllr_closed : every (GhostNGram.checkLocal c3261M c3261S 3) c3261tllr.values = true := by
  decide +kernel
theorem c3261tll_closed : every (GhostNGram.checkLocal c3261M c3261S 3) c3261tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 741258933279556) c3261tlll c3261tllr (by decide +kernel) c3261tlll_closed c3261tllr_closed
theorem c3261tlrl_closed : every (GhostNGram.checkLocal c3261M c3261S 3) c3261tlrl.values = true := by
  decide +kernel
theorem c3261tlrr_closed : every (GhostNGram.checkLocal c3261M c3261S 3) c3261tlrr.values = true := by
  decide +kernel
theorem c3261tlr_closed : every (GhostNGram.checkLocal c3261M c3261S 3) c3261tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2443877702909101) c3261tlrl c3261tlrr (by decide +kernel) c3261tlrl_closed c3261tlrr_closed
theorem c3261tl_closed : every (GhostNGram.checkLocal c3261M c3261S 3) c3261tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1642856883345896) c3261tll c3261tlr (by decide +kernel) c3261tll_closed c3261tlr_closed
theorem c3261trll_closed : every (GhostNGram.checkLocal c3261M c3261S 3) c3261trll.values = true := by
  decide +kernel
theorem c3261trlr_closed : every (GhostNGram.checkLocal c3261M c3261S 3) c3261trlr.values = true := by
  decide +kernel
theorem c3261trl_closed : every (GhostNGram.checkLocal c3261M c3261S 3) c3261trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1642855055522487) c3261trll c3261trlr (by decide +kernel) c3261trll_closed c3261trlr_closed
theorem c3261trrl_closed : every (GhostNGram.checkLocal c3261M c3261S 3) c3261trrl.values = true := by
  decide +kernel
theorem c3261trrr_closed : every (GhostNGram.checkLocal c3261M c3261S 3) c3261trrr.values = true := by
  decide +kernel
theorem c3261trr_closed : every (GhostNGram.checkLocal c3261M c3261S 3) c3261trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1624506072798939) c3261trrl c3261trrr (by decide +kernel) c3261trrl_closed c3261trrr_closed
theorem c3261tr_closed : every (GhostNGram.checkLocal c3261M c3261S 3) c3261tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1202253368317391) c3261trl c3261trr (by decide +kernel) c3261trl_closed c3261trr_closed
theorem c3261t_closed : every (GhostNGram.checkLocal c3261M c3261S 3) c3261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1642855056502102) c3261tl c3261tr (by decide +kernel) c3261tl_closed c3261tr_closed
noncomputable def c3261 : VerifiedNonhalting4 := ⟨c3261M,
  GhostNGram.check_neverHalts c3261M c3261S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3261t_closed)⟩
noncomputable def c3262M : Machine 4 := unpackMachine4 18956933577
noncomputable def c3262tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa8880f7c2e447003df0d8002800040e0001378ca0400000f3795000a79bd03a3868007bd4c61a001ef5000280079a0000000006000001e6f1804456001ef500000003281
noncomputable def c3262tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8e30001db7f18c00076df015003ce2fca8880075cf4470001db7d1158000a9f8e1a0002a7e2ba8000383c63003df0d80540000383c36a0000e0f1868000a9f
noncomputable def c3262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2442763664438) c3262tl c3262tr
noncomputable def c3262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1e679bc0038000), (unpackWindows 10 3 5 0x318c471844705447186c70d445602a00028000), c3262t⟩
theorem c3262tl_closed : every (GhostNGram.checkLocal c3262M c3262S 2) c3262tl.values = true := by
  decide +kernel
theorem c3262tr_closed : every (GhostNGram.checkLocal c3262M c3262S 2) c3262tr.values = true := by
  decide +kernel
theorem c3262t_closed : every (GhostNGram.checkLocal c3262M c3262S 2) c3262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2442763664438) c3262tl c3262tr (by decide +kernel) c3262tl_closed c3262tr_closed
noncomputable def c3262 : VerifiedNonhalting4 := ⟨c3262M,
  GhostNGram.check_neverHalts c3262M c3262S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3262t_closed)⟩
noncomputable def c3263M : Machine 4 := unpackMachine4 21516933217
noncomputable def c3263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc0cccce3f3b03f0ff40f10fc43f000c0cf03fc0c0e
noncomputable def c3263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3263t⟩
theorem c3263t_closed : every (GhostNGram.checkLocal c3263M c3263S 1) c3263t.values = true := by
  decide +kernel
noncomputable def c3263 : VerifiedNonhalting4 := ⟨c3263M,
  GhostNGram.check_neverHalts c3263M c3263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3263t_closed)⟩
noncomputable def c3264M : Machine 4 := unpackMachine4 22796933377
noncomputable def c3264tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0x53d3448400073cb15000a6d2c5400000c5016f1bf7d25256f7a6de00002c31405bc6ddf494005de9b580546ddf4940050073c800000003000003cb0c00002d2c30095b007bd40546fdf494
noncomputable def c3264tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 15 0x1400080e465ddf6e6719777db9946500d6e65bc698e5816f11f39607194035b991511d7960656edaf17195bbebc5c51947bf76d465a6dddb71969b776dc651efddb454698e581
noncomputable def c3264tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 383045921) c3264tll c3264tlr
noncomputable def c3264trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 15 0x52000070395bdf4e31b19401e6ce6f1a6d82b91977a668ec65de99a39bc47be0ae95bb7771f85469b604e46500799780177d1846005b4b203a56c0014361511cf813a56efddc7e
noncomputable def c3264trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 15 0x1b707bebdf6f8bf7a74db729b6bdf6f8b77a74f18001f3bf158b77a74c562fde9d3460de98ede59adddfa7966bf77e9c5229b532f966000347c52073d32f4600075cff1837a63b7
noncomputable def c3264tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 117306296067) c3264trl c3264trr
noncomputable def c3264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 351455246) c3264tl c3264tr
noncomputable def c3264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 2 6 0xbf7b771efa6dde91cfb4b3cb007000), (unpackWindows 7 2 6 0x6f1c6546595b151005000), c3264t⟩
theorem c3264tll_closed : every (GhostNGram.checkLocal c3264M c3264S 1) c3264tll.values = true := by
  decide +kernel
theorem c3264tlr_closed : every (GhostNGram.checkLocal c3264M c3264S 1) c3264tlr.values = true := by
  decide +kernel
theorem c3264tl_closed : every (GhostNGram.checkLocal c3264M c3264S 1) c3264tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 383045921) c3264tll c3264tlr (by decide +kernel) c3264tll_closed c3264tlr_closed
theorem c3264trl_closed : every (GhostNGram.checkLocal c3264M c3264S 1) c3264trl.values = true := by
  decide +kernel
theorem c3264trr_closed : every (GhostNGram.checkLocal c3264M c3264S 1) c3264trr.values = true := by
  decide +kernel
theorem c3264tr_closed : every (GhostNGram.checkLocal c3264M c3264S 1) c3264tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 117306296067) c3264trl c3264trr (by decide +kernel) c3264trl_closed c3264trr_closed
theorem c3264t_closed : every (GhostNGram.checkLocal c3264M c3264S 1) c3264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 351455246) c3264tl c3264tr (by decide +kernel) c3264tl_closed c3264tr_closed
noncomputable def c3264 : VerifiedNonhalting4 := ⟨c3264M,
  GhostNGram.check_neverHalts c3264M c3264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3264t_closed)⟩
noncomputable def c3265M : Machine 4 := unpackMachine4 22796933577
noncomputable def c3265tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x17393de2dcc9000053de2dcc9000b93de2dcc900000000f78950000000003281000003de232810000501ef5ca12e73900007bf02e73901ef17e4ce73901ef17e4000b901ef17e400000000001800000001ef11800000500007ba00173901ef17e4ce73900007bf0
noncomputable def c3265tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x50000040e2e7390001bcf1ce7390001bcf1ce73901ef5cf10173901ef5cf12e73901ef5cf1017390001bcf1ce739000ebcf101739000ebcf12e739000ebcf1ce739000f78e5ce7393de2dcc901739000f78e52e739000f78e5000b9000ebcf1000b901ef5cf1
noncomputable def c3265tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 817182990851273) c3265tll c3265tlr
noncomputable def c3265trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0xce7393de2f966017393de2f9662e7393de2f966000053de2f9662e739000f7e56ce739000f7e56000b93de2f966000b9000f7e562e73901ef1e36ce73901ef1e36000b901ef1e360173900007e2e2e73900007e2ece73900007e2e0173901ef1e3601739000f7e56
noncomputable def c3265trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0xce73c000075df0173c000075df2e73c000075df2e73c000f7ac7000a8000f7ac70173c000f7ac7ce73c000f7ac72e73201ef16bf000b201ef16bf0173201ef16bf2e73c00000d9fce73900000e6e000a800000383ce73c00000383ce73c00000d9fce73201ef16bf
noncomputable def c3265tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 817181952577134) c3265trl c3265trr
noncomputable def c3265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 21507281934) c3265tl c3265tr
noncomputable def c3265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 4 5 0xf701ef10000700000), (unpackWindows 6 4 5 0xce7392e73901739000b90000500000), c3265t⟩
theorem c3265tll_closed : every (GhostNGram.checkLocal c3265M c3265S 3) c3265tll.values = true := by
  decide +kernel
theorem c3265tlr_closed : every (GhostNGram.checkLocal c3265M c3265S 3) c3265tlr.values = true := by
  decide +kernel
theorem c3265tl_closed : every (GhostNGram.checkLocal c3265M c3265S 3) c3265tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 817182990851273) c3265tll c3265tlr (by decide +kernel) c3265tll_closed c3265tlr_closed
theorem c3265trl_closed : every (GhostNGram.checkLocal c3265M c3265S 3) c3265trl.values = true := by
  decide +kernel
theorem c3265trr_closed : every (GhostNGram.checkLocal c3265M c3265S 3) c3265trr.values = true := by
  decide +kernel
theorem c3265tr_closed : every (GhostNGram.checkLocal c3265M c3265S 3) c3265tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 817181952577134) c3265trl c3265trr (by decide +kernel) c3265trl_closed c3265trr_closed
theorem c3265t_closed : every (GhostNGram.checkLocal c3265M c3265S 3) c3265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 21507281934) c3265tl c3265tr (by decide +kernel) c3265tl_closed c3265tr_closed
noncomputable def c3265 : VerifiedNonhalting4 := ⟨c3265M,
  GhostNGram.check_neverHalts c3265M c3265S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3265t_closed)⟩
noncomputable def c3266M : Machine 4 := unpackMachine4 24077253217
noncomputable def c3266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0fc703dc3f4ff000c0cf00fc00f1
noncomputable def c3266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0cf03fc3fccce3308fc23038fce
noncomputable def c3266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c3266tl c3266tr
noncomputable def c3266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3266t⟩
theorem c3266tl_closed : every (GhostNGram.checkLocal c3266M c3266S 1) c3266tl.values = true := by
  decide +kernel
theorem c3266tr_closed : every (GhostNGram.checkLocal c3266M c3266S 1) c3266tr.values = true := by
  decide +kernel
theorem c3266t_closed : every (GhostNGram.checkLocal c3266M c3266S 1) c3266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c3266tl c3266tr (by decide +kernel) c3266tl_closed c3266tr_closed
noncomputable def c3266 : VerifiedNonhalting4 := ⟨c3266M,
  GhostNGram.check_neverHalts c3266M c3266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3266t_closed)⟩
noncomputable def c3267M : Machine 4 := unpackMachine4 24077413217
noncomputable def c3267tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf36958c6203ce34694a00079e00000000ca040004da32818c68001e78291a00079e0000000006000001e6d180000a001e680b4a00079e0
noncomputable def c3267tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa462005e8880029e6d40e000a79be88a3188017a222d2803ce34694a00f38d12d2203ce34694880f38d1016803ce344002800040e
noncomputable def c3267tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2824076212433) c3267tll c3267tlr
noncomputable def c3267trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa528000317a948800744e8c68000317a91a0000c5e8c62001d13a918800744ea522005e888b4a0007c2e016803cf0f8b48800744e
noncomputable def c3267trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2d30001d73e9140000b9fa5300002e7c05400f37b78d300000e0e94c00003832d28005e98a94a0017a6201500000e0e3140000b9f
noncomputable def c3267tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24160156258) c3267trl c3267trr
noncomputable def c3267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 775375911458) c3267tl c3267tr
noncomputable def c3267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1e679b40038000), (unpackWindows 11 3 5 0x14a50b4a52348c6802d29489691a46318c40028000), c3267t⟩
theorem c3267tll_closed : every (GhostNGram.checkLocal c3267M c3267S 2) c3267tll.values = true := by
  decide +kernel
theorem c3267tlr_closed : every (GhostNGram.checkLocal c3267M c3267S 2) c3267tlr.values = true := by
  decide +kernel
theorem c3267tl_closed : every (GhostNGram.checkLocal c3267M c3267S 2) c3267tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2824076212433) c3267tll c3267tlr (by decide +kernel) c3267tll_closed c3267tlr_closed
theorem c3267trl_closed : every (GhostNGram.checkLocal c3267M c3267S 2) c3267trl.values = true := by
  decide +kernel
theorem c3267trr_closed : every (GhostNGram.checkLocal c3267M c3267S 2) c3267trr.values = true := by
  decide +kernel
theorem c3267tr_closed : every (GhostNGram.checkLocal c3267M c3267S 2) c3267tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24160156258) c3267trl c3267trr (by decide +kernel) c3267trl_closed c3267trr_closed
theorem c3267t_closed : every (GhostNGram.checkLocal c3267M c3267S 2) c3267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 775375911458) c3267tl c3267tr (by decide +kernel) c3267tl_closed c3267tr_closed
noncomputable def c3267 : VerifiedNonhalting4 := ⟨c3267M,
  GhostNGram.check_neverHalts c3267M c3267S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3267t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
