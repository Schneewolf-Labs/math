import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part150
noncomputable def c256M : Machine 4 := unpackMachine4 1113508657
noncomputable def c256tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf3ff030f3c3c3cc3f3000c0c30f0c3cf0
noncomputable def c256tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c7f3103c7ffc33f3cfc3ff0031
noncomputable def c256tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c256tll c256tlr
noncomputable def c256trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd0334ccdf337c0dffc400d3037f0d
noncomputable def c256trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c38f0efc38c0e00c8332003bc0e
noncomputable def c256tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c256trl c256trr
noncomputable def c256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c256tl c256tr
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c256t⟩
theorem c256tll_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tll.values = true := by
  decide +kernel
theorem c256tlr_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tlr.values = true := by
  decide +kernel
theorem c256tl_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c256tll c256tlr (by decide +kernel) c256tll_closed c256tlr_closed
theorem c256trl_closed : every (GhostNGram.checkLocal c256M c256S 1) c256trl.values = true := by
  decide +kernel
theorem c256trr_closed : every (GhostNGram.checkLocal c256M c256S 1) c256trr.values = true := by
  decide +kernel
theorem c256tr_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c256trl c256trr (by decide +kernel) c256trl_closed c256trr_closed
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c256tl c256tr (by decide +kernel) c256tl_closed c256tr_closed
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 1177508657
noncomputable def c257tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cf3c3ff030f0f3000c0c30f0c3f30
noncomputable def c257tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff1fcc40f1f3c4031fcf3cfcfff3c31
noncomputable def c257tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c257tll c257tlr
noncomputable def c257trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32f334fcdff340cd3037c0dfc34ccd
noncomputable def c257trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33c3bf0e03cfc0e0fc800e303830e
noncomputable def c257tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c257trl c257trr
noncomputable def c257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c257tl c257tr
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c257t⟩
theorem c257tll_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tll.values = true := by
  decide +kernel
theorem c257tlr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tlr.values = true := by
  decide +kernel
theorem c257tl_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c257tll c257tlr (by decide +kernel) c257tll_closed c257tlr_closed
theorem c257trl_closed : every (GhostNGram.checkLocal c257M c257S 1) c257trl.values = true := by
  decide +kernel
theorem c257trr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257trr.values = true := by
  decide +kernel
theorem c257tr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c257trl c257trr (by decide +kernel) c257trl_closed c257trr_closed
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c257tl c257tr (by decide +kernel) c257tl_closed c257tr_closed
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 1241508657
noncomputable def c258tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cf3c3ff030f0f3000c0c30f0c3f30
noncomputable def c258tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff1fcc40f1f3c4031fcf3cfcfff3c31
noncomputable def c258tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c258tll c258tlr
noncomputable def c258trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32f334fcdff340cd3037c0dfc34ccd
noncomputable def c258trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff0e03cc30e0038c0ef038f0e
noncomputable def c258tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c258trl c258trr
noncomputable def c258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c258tl c258tr
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c258t⟩
theorem c258tll_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tll.values = true := by
  decide +kernel
theorem c258tlr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tlr.values = true := by
  decide +kernel
theorem c258tl_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c258tll c258tlr (by decide +kernel) c258tll_closed c258tlr_closed
theorem c258trl_closed : every (GhostNGram.checkLocal c258M c258S 1) c258trl.values = true := by
  decide +kernel
theorem c258trr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258trr.values = true := by
  decide +kernel
theorem c258tr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c258trl c258trr (by decide +kernel) c258trl_closed c258trr_closed
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c258tl c258tr (by decide +kernel) c258tl_closed c258tr_closed
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 218308657
noncomputable def c259tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x10748c090640000302c1900000c0adac000030201560000a04000000328100000000600ab28000180000a00016300558003815
noncomputable def c259tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x30e0ec4bd60c000100f16d0000c33362c000e90cd8b000cd520000383a458002807072e01b001c2ce8c830000403
noncomputable def c259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3395708519950) c259tl c259tr
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe038380018000), (unpackWindows 12 3 5 0xc5b56d6006c1b16015783210646b06320c00180028000), c259t⟩
theorem c259tl_closed : every (GhostNGram.checkLocal c259M c259S 2) c259tl.values = true := by
  decide +kernel
theorem c259tr_closed : every (GhostNGram.checkLocal c259M c259S 2) c259tr.values = true := by
  decide +kernel
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 2) c259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3395708519950) c259tl c259tr (by decide +kernel) c259tl_closed c259tr_closed
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 602308657
noncomputable def c260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fc380030c38c0ef038f0e0008fcdff34ccdf037f0df33400e
noncomputable def c260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c260tl c260tr
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c260t⟩
theorem c260tl_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tl.values = true := by
  decide +kernel
theorem c260tr_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tr.values = true := by
  decide +kernel
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c260tl c260tr (by decide +kernel) c260tl_closed c260tr_closed
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 858308657
noncomputable def c261tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x383a458002807072ede120000c0800041d2302de2a000183800000032810156000e054002800058c00000000600ab2800018001560000a052648000302
noncomputable def c261tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x36ec00337cedbb000cdf3b6f0000120cdbc0003ac3000c383b72f76d819cb62324c000120edbc000ce5601b601c30e8dbc000ce5601b60672d8b0930000483
noncomputable def c261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3808964906034) c261tl c261tr
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x701c1c00300018000), (unpackWindows 14 3 5 0x376d80dbb6f06de2dbb1b760157bc25264e126324c00180028000), c261t⟩
theorem c261tl_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tl.values = true := by
  decide +kernel
theorem c261tr_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tr.values = true := by
  decide +kernel
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 2) c261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3808964906034) c261tl c261tr (by decide +kernel) c261tl_closed c261tr_closed
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 1242308657
noncomputable def c262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc40f1f3c7c31f3f3ffcfcc4f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc33303cff0e0c38f0e00ccc0e000800e3f37f0d3337ccdff37c0e
noncomputable def c262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c262tl c262tr
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c262t⟩
theorem c262tl_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tl.values = true := by
  decide +kernel
theorem c262tr_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tr.values = true := by
  decide +kernel
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c262tl c262tr (by decide +kernel) c262tl_closed c262tr_closed
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 91108657
noncomputable def c263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf1f0c7f31f3f0f3cfcf3ffc30f3cf0ffc033000c3c30fcc3c3c
noncomputable def c263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c3bf0ef03800e303830eff37ccd3f37f0dffc7c0d3334002
noncomputable def c263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c263tl c263tr
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c263t⟩
theorem c263tl_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tl.values = true := by
  decide +kernel
theorem c263tr_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tr.values = true := by
  decide +kernel
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c263tl c263tr (by decide +kernel) c263tl_closed c263tr_closed
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 155108657
noncomputable def c264tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c264tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3100c7c310cc7cfcf0f0f3cfcf3ffc
noncomputable def c264tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c264tll c264tlr
noncomputable def c264trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd3337ccd0f37f0df3c7ff1f0340cd
noncomputable def c264trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c38f0efc38c0e0008302003bc0e
noncomputable def c264tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c264trl c264trr
noncomputable def c264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c264tl c264tr
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c264t⟩
theorem c264tll_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tll.values = true := by
  decide +kernel
theorem c264tlr_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tlr.values = true := by
  decide +kernel
theorem c264tl_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c264tll c264tlr (by decide +kernel) c264tll_closed c264tlr_closed
theorem c264trl_closed : every (GhostNGram.checkLocal c264M c264S 1) c264trl.values = true := by
  decide +kernel
theorem c264trr_closed : every (GhostNGram.checkLocal c264M c264S 1) c264trr.values = true := by
  decide +kernel
theorem c264tr_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c264trl c264trr (by decide +kernel) c264trl_closed c264trr_closed
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c264tl c264tr (by decide +kernel) c264tl_closed c264tr_closed
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 219108657
noncomputable def c265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c3bf0ef03800e303830e0008fcdff34ccdf037f0df334302
noncomputable def c265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c265tl c265tr
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c265t⟩
theorem c265tl_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tl.values = true := by
  decide +kernel
theorem c265tr_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tr.values = true := by
  decide +kernel
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c265tl c265tr (by decide +kernel) c265tl_closed c265tr_closed
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 411108657
noncomputable def c266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc380030c38c0ef038f0e0008fcdff34ccdf037f0df33400e
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c266t⟩
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tl.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tr.values = true := by
  decide +kernel
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 475108657
noncomputable def c267tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f3cf0ffc0f3000c0c30f0c3f30
noncomputable def c267tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7c31fcc7ffc3cf3f3cf3f0031
noncomputable def c267tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c267tll c267tlr
noncomputable def c267trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff37ccd3f340cdffc7c0dfc34ccd
noncomputable def c267trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0efc3bc0e0c0800e303830e
noncomputable def c267tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c267trl c267trr
noncomputable def c267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c267tl c267tr
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c267t⟩
theorem c267tll_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tll.values = true := by
  decide +kernel
theorem c267tlr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tlr.values = true := by
  decide +kernel
theorem c267tl_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c267tll c267tlr (by decide +kernel) c267tll_closed c267tlr_closed
theorem c267trl_closed : every (GhostNGram.checkLocal c267M c267S 1) c267trl.values = true := by
  decide +kernel
theorem c267trr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267trr.values = true := by
  decide +kernel
theorem c267tr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c267trl c267trr (by decide +kernel) c267trl_closed c267trr_closed
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c267tl c267tr (by decide +kernel) c267tl_closed c267tr_closed
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 539108657
noncomputable def c268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc380030c38c0ef038f0e0008fcdff34ccdf037f0df33400e
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c268t⟩
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tl.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tr.values = true := by
  decide +kernel
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 603108657
noncomputable def c269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc380030c38c0ef038f0e0008fcdff34ccdf037f0df33400e
noncomputable def c269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c269tl c269tr
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c269t⟩
theorem c269tl_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tl.values = true := by
  decide +kernel
theorem c269tr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tr.values = true := by
  decide +kernel
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c269tl c269tr (by decide +kernel) c269tl_closed c269tr_closed
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 731108657
noncomputable def c270tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f3cf0ffc0f3000c0c30f0c3f30
noncomputable def c270tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c7ffc3cf3f3cf3f3c31
noncomputable def c270tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c270tll c270tlr
noncomputable def c270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccf0efc3bc0e0038c0e0c380023f37fcd3337c0dfc340cdf334302
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c270t⟩
theorem c270tll_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tll.values = true := by
  decide +kernel
theorem c270tlr_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tlr.values = true := by
  decide +kernel
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c270tll c270tlr (by decide +kernel) c270tll_closed c270tlr_closed
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tr.values = true := by
  decide +kernel
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 795108657
noncomputable def c271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c4f31fcc4c31f3f3ffcf0c4f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333c3bf0ef03800e303830eff37ccd3f37f0dffc7c0d3334002
noncomputable def c271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c271tl c271tr
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c271t⟩
theorem c271tl_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tl.values = true := by
  decide +kernel
theorem c271tr_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tr.values = true := by
  decide +kernel
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c271tl c271tr (by decide +kernel) c271tl_closed c271tr_closed
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 1051108657
noncomputable def c272tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff030f00f000c3c30fcc3cf0
noncomputable def c272tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7c31fcc4ffcfcf0cfcf3f3ffc
noncomputable def c272tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c272tll c272tlr
noncomputable def c272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccf0efc3bc0e0038c0e0c3bfcdf334fcdfc343f1ffc7c0d3334002
noncomputable def c272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c272tl c272tr
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c272t⟩
theorem c272tll_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tll.values = true := by
  decide +kernel
theorem c272tlr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tlr.values = true := by
  decide +kernel
theorem c272tl_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c272tll c272tlr (by decide +kernel) c272tll_closed c272tlr_closed
theorem c272tr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tr.values = true := by
  decide +kernel
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c272tl c272tr (by decide +kernel) c272tl_closed c272tr_closed
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 1115108657
noncomputable def c273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc380330c38c0ef038f0e0008fcdff34ccdf037f0df33400e
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c273t⟩
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tl.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tr.values = true := by
  decide +kernel
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 1179108657
noncomputable def c274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc40f1f3c7c31f3f3ffcfcc4f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333fc380330c38c0ef038f0e030bfcd000bccdfc34ccd3f3400e
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c274t⟩
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tl.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tr.values = true := by
  decide +kernel
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 1243108657
noncomputable def c275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc40f1f3c7c31f3f3ffcfcc4f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f300cc0f33c3bc0e0c3bf0e003bfcd000bccdfc34ccd3f34c0e
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c275t⟩
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tl.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tr.values = true := by
  decide +kernel
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 219908657
noncomputable def c276tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x10748e090740000382c1d00000e0afbc000038201560000a04000000328100000000600ab28000180000a00016300558003815
noncomputable def c276tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x38e0ec4bde0e000100f17d8000c333e2e000e90cf8b800cdd20000383a458002807072e01f001c2ee8e838000403
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3400003487246) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe038380018000), (unpackWindows 12 3 5 0xc5f77de007c1f17015783a10746f073a0e001c0028000), c276t⟩
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 2) c276tl.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 2) c276tr.values = true := by
  decide +kernel
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 2) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3400003487246) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 859908657
noncomputable def c277tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x10748e092748000382d9d20000e0b79d800038201560000a04000000328100000000600ab28000180000a00016300558003815
noncomputable def c277tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1f7cb72d9b3bc800ce5601f60672d9b79d819cb66000a01c1cb807d8070cbade6a00018380000e0e9160001cb72c78fbc800ce56
noncomputable def c277tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 96035714) c277tll c277tlr
noncomputable def c277trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1f76e5b3cb79d800ccf201f6ce5b3cb79db396cf2000f6e5b9b8fbcdb96e6e000ece5b9b8fbcb396e6ecef2ce5b9bb3bcdb96e6e
noncomputable def c277trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcef3cb7376f3bc819cddb000fcb7376cfbcf2dcddb3ef2000eb0c0038e0edcb3a4e000120f3b38000483cef200036ccfbc819cddb
noncomputable def c277tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3821945842930) c277trl c277trr
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3821970246502) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x72dc03396e599cb00701c1c00300018000), (unpackWindows 12 3 5 0xde7603ef3bc9f790157b3a5274e7673a4e001c0028000), c277t⟩
theorem c277tll_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tll.values = true := by
  decide +kernel
theorem c277tlr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tlr.values = true := by
  decide +kernel
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 96035714) c277tll c277tlr (by decide +kernel) c277tll_closed c277tlr_closed
theorem c277trl_closed : every (GhostNGram.checkLocal c277M c277S 2) c277trl.values = true := by
  decide +kernel
theorem c277trr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277trr.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3821945842930) c277trl c277trr (by decide +kernel) c277trl_closed c277trr_closed
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 2) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3821970246502) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 92708657
noncomputable def c278tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c00f0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c278tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc4c31fcf3cfcfff3c31
noncomputable def c278tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c278tll c278tlr
noncomputable def c278trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf337c0df3c4ff1ffc7f0d
noncomputable def c278trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0efc3bc0e00c800e303830e
noncomputable def c278tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c278trl c278trr
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c278t⟩
theorem c278tll_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tll.values = true := by
  decide +kernel
theorem c278tlr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tlr.values = true := by
  decide +kernel
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c278tll c278tlr (by decide +kernel) c278tll_closed c278tlr_closed
theorem c278trl_closed : every (GhostNGram.checkLocal c278M c278S 1) c278trl.values = true := by
  decide +kernel
theorem c278trr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278trr.values = true := by
  decide +kernel
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c278trl c278trr (by decide +kernel) c278trl_closed c278trr_closed
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 156708657
noncomputable def c279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc40f1f3c7c31f3f3ffcfcc4f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33c3bf0ef03800e303830eff37ccd3f37f0df03430d3334032
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c279t⟩
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tl.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tr.values = true := by
  decide +kernel
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 220708657
noncomputable def c280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc380c30c38c0ef038f0e00c8fcdff34ccdf037f0df33400e
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c280t⟩
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tl.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tr.values = true := by
  decide +kernel
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 412708657
noncomputable def c281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf1f0c7f31f3f0f3cfcf3ffc30f3cf0ffc033000c3c30fcc3c3c
noncomputable def c281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33c3bf0ef03800e303830eff37ccd3f37f0dffc7c0d3334032
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c281t⟩
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tl.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tr.values = true := by
  decide +kernel
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 476708657
noncomputable def c282tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0ff0ffc0cf000c3c30fcc3cf0
noncomputable def c282tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4331fcc7ffc3cf3f3cf3f3c31
noncomputable def c282tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c282tll c282tlr
noncomputable def c282trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff343cd3f34ccdffc7c0dfc37ccd
noncomputable def c282trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0efc3bc0e0cc800e303830e
noncomputable def c282tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c282trl c282trr
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c282t⟩
theorem c282tll_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tll.values = true := by
  decide +kernel
theorem c282tlr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tlr.values = true := by
  decide +kernel
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c282tll c282tlr (by decide +kernel) c282tll_closed c282tlr_closed
theorem c282trl_closed : every (GhostNGram.checkLocal c282M c282S 1) c282trl.values = true := by
  decide +kernel
theorem c282trr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282trr.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c282trl c282trr (by decide +kernel) c282trl_closed c282trr_closed
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 540708657
noncomputable def c283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33c3bf0ef03800e303830e00c8fcdff34ccdf037f0df334332
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c283t⟩
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tl.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tr.values = true := by
  decide +kernel
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 604708657
noncomputable def c284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc40f1f3c7c31f3f3ffcfcc4f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3000c3033c3bc0e0c3bf0e003bfcd00cbccdfc34ccd3f34c0e
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c284t⟩
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tl.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tr.values = true := by
  decide +kernel
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 732708657
noncomputable def c285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc380f30c38c0ef038f0e00c8fcdff34ccdf037f0df33400e
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c285t⟩
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tl.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tr.values = true := by
  decide +kernel
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 796708657
noncomputable def c286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc40f1f3c7c31f3f3ffcfcc4f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf33c3bf0ef03800e303830eff37ccd3f37f0df034f0d3334032
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c286t⟩
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tl.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tr.values = true := by
  decide +kernel
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 860708657
noncomputable def c287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc380f30c38c0ef038f0e00c8fcdff34ccdf037f0df33400e
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c287t⟩
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tl.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tr.values = true := by
  decide +kernel
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 1052708657
noncomputable def c288tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff030f3cf000c3c30fcc03f0
noncomputable def c288tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7c31fcc4ffcfcf0cfcf3f3ffc
noncomputable def c288tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c288tll c288tlr
noncomputable def c288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccf0efc3bc0e0038c0e0c3bfcdf334fcdfc343f1ffc7c0d3334032
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c288t⟩
theorem c288tll_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tll.values = true := by
  decide +kernel
theorem c288tlr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tlr.values = true := by
  decide +kernel
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c288tll c288tlr (by decide +kernel) c288tll_closed c288tlr_closed
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tr.values = true := by
  decide +kernel
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 1116708657
noncomputable def c289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c7c31fcc4ffc33f3cfcfff0f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccf0efc3bc0e0038c0e0c3bfcdf334fcdfc343f1ffc7c0d3334032
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c289t⟩
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tl.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tr.values = true := by
  decide +kernel
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 1180708657
noncomputable def c290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc40f1f3c7c31f3f3ffcfcc4f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3fc380f30c38c0ef038f0e0fcbfcd00cbccdfc34ccd3f3400e
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c290t⟩
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tl.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tr.values = true := by
  decide +kernel
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 1244708657
noncomputable def c291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3fc380f30c38c0ef038f0e00c8fcdff34ccdf037f0df33400e
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c291t⟩
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tl.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tr.values = true := by
  decide +kernel
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 1308868657
noncomputable def c292tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c4f0f13c0c4f33cfccf3f031fc0f3c3300c0f00330000c3f03030cc0333c
noncomputable def c292tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc0fff03c0c0f3cc3bf30e0f03cf0cdfc334fcf1033c43cf1ff3c4330e
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c292t⟩
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tl.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tr.values = true := by
  decide +kernel
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 2) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 2589028657
noncomputable def c293t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f03c08330e3c33400f103fc403cd3c0c4303c0cff030f0000c3f03000fc00331
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 3 3 2 0xf0c0), c293t⟩
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 2) c293t.values = true := by
  decide +kernel
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 2589188657
noncomputable def c294tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c400313c0c403310c3c0303c000c03030fc0c030fc
noncomputable def c294tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303c300e0cc38000f00f3403023c03400cd3c3340f02
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 3 3 2 0xf0c0), c294t⟩
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tl.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tr.values = true := by
  decide +kernel
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 2) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 2589828657
noncomputable def c295tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0f3fff00c0f3f3f0ff3c033f00ffc3f0f0ffcc030f0ff0c00030fc0c00c30fccc03cf0
noncomputable def c295tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303c330e0fc38ffcd3cf340fcd03c08fccd003c4f0cd03cc4fc3100cc4f3313fcc403cd
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c295t⟩
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tl.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tr.values = true := by
  decide +kernel
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 2) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 2589988657
noncomputable def c296tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf031030c433f00ffc0303c0fcc030f0000c3f0300ccc03cf0
noncomputable def c296tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303c030203c08330e0333403cd03cc400f13c3340fcd
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c296t⟩
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tl.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tr.values = true := by
  decide +kernel
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 2) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 2590148657
noncomputable def c297tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c030f0fc3c3f330000c3f030ff0c3ff30
noncomputable def c297tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c43c3c3c0c7fff00cfc3f3f00ffc0303c
noncomputable def c297tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c297tll c297tlr
noncomputable def c297tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303c330e0fc380c023ff34000203c08f3cd3f33403cd003c4f33103cc4ff313c3340fcd
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c297t⟩
theorem c297tll_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tll.values = true := by
  decide +kernel
theorem c297tlr_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tlr.values = true := by
  decide +kernel
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c297tll c297tlr (by decide +kernel) c297tll_closed c297tlr_closed
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tr.values = true := by
  decide +kernel
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 2) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 2590628657
noncomputable def c298t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f03cc8330e00f3400f13c3340fcd3c0c43ff00c0f030f0000c3f0300cfc00331
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3300), (unpackWindows 3 3 2 0xf0c0), c298t⟩
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 2) c298t.values = true := by
  decide +kernel
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 2590788657
noncomputable def c299tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00c4f0313c3f3f0fc300c730f00c0f3f030000c330300c3c3f03c
noncomputable def c299tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f00d3033433f13cfc7f3f1003c4f0f100cc4c331f0cc7f0f1
noncomputable def c299tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c299tll c299tlr
noncomputable def c299trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fccbff32fccc80f320fccbc3cd0ccc803cd3c337f0cd30f34f332
noncomputable def c299trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc0fff03ff00f0303c3c0ffcc38300ffc038330e3cc38f00f
noncomputable def c299tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c299trl c299trr
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0xfcf0fc300), c299t⟩
theorem c299tll_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tll.values = true := by
  decide +kernel
theorem c299tlr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tlr.values = true := by
  decide +kernel
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c299tll c299tlr (by decide +kernel) c299tll_closed c299tlr_closed
theorem c299trl_closed : every (GhostNGram.checkLocal c299M c299S 2) c299trl.values = true := by
  decide +kernel
theorem c299trr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299trr.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c299trl c299trr (by decide +kernel) c299trl_closed c299trr_closed
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 2) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 2590948657
noncomputable def c300tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cd00f3700f1c0cc400f1303c7303c3c0c430f0000c3f0300c0f00331
noncomputable def c300tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330fccc3f0c0f3c3380c0f3303f33f20cc38cf3203ccb0f320cfcb330e
noncomputable def c300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197581) c300tl c300tr
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c300t⟩
theorem c300tl_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tl.values = true := by
  decide +kernel
theorem c300tr_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tr.values = true := by
  decide +kernel
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 2) c300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197581) c300tl c300tr (by decide +kernel) c300tl_closed c300tr_closed
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 2591428657
noncomputable def c301tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf00f3c030f00fcc3ff30fc3c3fc300ccc3f030000c030300f0c3f330
noncomputable def c301tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c4fc310f3f000313c0c4303c0f0f03ff00cfc3f3f0fffc030fc
noncomputable def c301tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c301tll c301tlr
noncomputable def c301trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3340ccd3cc34ff0d0033403f13c034ff313ccc40f31003c4fc0d
noncomputable def c301trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c0f0f038330e0fc38033203cc80fcd00f34f3cd3ff34300e
noncomputable def c301tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c301trl c301trr
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c301t⟩
theorem c301tll_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tll.values = true := by
  decide +kernel
theorem c301tlr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tlr.values = true := by
  decide +kernel
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c301tll c301tlr (by decide +kernel) c301tll_closed c301tlr_closed
theorem c301trl_closed : every (GhostNGram.checkLocal c301M c301S 2) c301trl.values = true := by
  decide +kernel
theorem c301trr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301trr.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c301trl c301trr (by decide +kernel) c301trl_closed c301trr_closed
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 2) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 2591748657
noncomputable def c302tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc4303c3c0c403310f3c033f0000c3f0300c3c03ff0
noncomputable def c302tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f00fc80ff20cc380f323c33403cd03f340cf2
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c302t⟩
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tl.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tr.values = true := by
  decide +kernel
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 2) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 3869028657
noncomputable def c303t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303c330e0003c03023c33400020c03803f13c0c400f10c0f00030fc0c000f00c3f0f00d
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c303t⟩
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 2) c303t.values = true := by
  decide +kernel
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 3869188657
noncomputable def c304t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f3c33403020cc38f031000c3f0300c0f000f1
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c304t⟩
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 2) c304t.values = true := by
  decide +kernel
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 3869828657
noncomputable def c305tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3c3c0c7fff0ff3c3f3f00c0f3f330ffcc00c30000c3f030ff0c3f0f0
noncomputable def c305tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc380c0f00c080f020cc38fccd3cf3400f13ccc4ff313c334ffcd
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c305t⟩
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tl.values = true := by
  decide +kernel
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tr.values = true := by
  decide +kernel
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 2) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 3869988657
noncomputable def c306t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc380c0f3c3340ccd00c08f031030c43330000c3f0300c0f000f1
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c306t⟩
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 2) c306t.values = true := by
  decide +kernel
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 3870148657
noncomputable def c307tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0313f0c4303cfcfc3fff00f0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c307tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0e0303c0f020300803020cc38f3cd3ff34f0cd3fcc400f13f3340002
noncomputable def c307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c307tl c307tr
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c307t⟩
theorem c307tl_closed : every (GhostNGram.checkLocal c307M c307S 2) c307tl.values = true := by
  decide +kernel
theorem c307tr_closed : every (GhostNGram.checkLocal c307M c307S 2) c307tr.values = true := by
  decide +kernel
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 2) c307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c307tl c307tr (by decide +kernel) c307tl_closed c307tr_closed
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 3870628657
noncomputable def c308t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f03cc8330e03f34f0cd00f3403323c0c43ff00c0f030f0000c3f0300cfc000f1
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3300), (unpackWindows 3 3 2 0xf0c0), c308t⟩
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 2) c308t.values = true := by
  decide +kernel
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 3870788657
noncomputable def c309tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccb03323c33430f1cc3c7f0cd003c4f031fc0c4303c000c3f0303c0f300f1
noncomputable def c309tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc0fff03c3c0f3303fcc0fcf03ff30e0303f330ef0cc8330e3cc3b0c0f
noncomputable def c309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c309tl c309tr
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c309t⟩
theorem c309tl_closed : every (GhostNGram.checkLocal c309M c309S 2) c309tl.values = true := by
  decide +kernel
theorem c309tr_closed : every (GhostNGram.checkLocal c309M c309S 2) c309tr.values = true := by
  decide +kernel
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 2) c309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c309tl c309tr (by decide +kernel) c309tl_closed c309tr_closed
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 3870948657
noncomputable def c310tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0ccb033230ccbf032cc0c8f03200ccbf0cdc03c4f0cd3c0c40030fc0c0303c003c4c032
noncomputable def c310tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff03f3c0f3f03fcc0fc303ccc0f0f03f300ffcc38300fccc3b30f23c038330e3cc380c0f
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c310t⟩
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tl.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tr.values = true := by
  decide +kernel
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 2) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 3871428657
noncomputable def c311tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf0003c3f0f0033c3f330000c3f030ff0c3ff30
noncomputable def c311tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff313c0c4fc313ccc430fcfffc0303c0f0f03cfc
noncomputable def c311tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c311tll c311tlr
noncomputable def c311trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffcd3c334fccd3cf34f30d00fc4f00d3f034ff0d
noncomputable def c311trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f0cc383f0e0003c300e030c8033203cc83c0e
noncomputable def c311tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c311trl c311trr
noncomputable def c311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c311tl c311tr
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c311t⟩
theorem c311tll_closed : every (GhostNGram.checkLocal c311M c311S 2) c311tll.values = true := by
  decide +kernel
theorem c311tlr_closed : every (GhostNGram.checkLocal c311M c311S 2) c311tlr.values = true := by
  decide +kernel
theorem c311tl_closed : every (GhostNGram.checkLocal c311M c311S 2) c311tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c311tll c311tlr (by decide +kernel) c311tll_closed c311tlr_closed
theorem c311trl_closed : every (GhostNGram.checkLocal c311M c311S 2) c311trl.values = true := by
  decide +kernel
theorem c311trr_closed : every (GhostNGram.checkLocal c311M c311S 2) c311trr.values = true := by
  decide +kernel
theorem c311tr_closed : every (GhostNGram.checkLocal c311M c311S 2) c311tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c311trl c311trr (by decide +kernel) c311trl_closed c311trr_closed
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 2) c311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c311tl c311tr (by decide +kernel) c311tl_closed c311tr_closed
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 3871588657
noncomputable def c312tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33c43cf13c3c7f031003c7f0f1fccf0333c3ccf0303c000c3f030fc0f0f031
noncomputable def c312tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc0fff03c0c0f3cc3bf30e0f03cc332f0ccbf0cdff3c4f0cd00cc8330e
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c312t⟩
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tl.values = true := by
  decide +kernel
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tr.values = true := by
  decide +kernel
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 2) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 3871748657
noncomputable def c313t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc380c0f033c803f203fc800f13c334303c000c3f0303c0c40332
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c313t⟩
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 2) c313t.values = true := by
  decide +kernel
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 5212868657
noncomputable def c314tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f3c3cf3c03f0ffc3330fcc3c3000c30300cc00f0
noncomputable def c314tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c7f3103c70f13ff3ffcfcf0cfcf3f3c31
noncomputable def c314tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c314tll c314tlr
noncomputable def c314trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3b30eff34c0ef038ccdf337c0dcfc7ff1fc34fcd
noncomputable def c314trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03f303003f00f300fc03fc38003c00c303
noncomputable def c314tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c314trl c314trr
noncomputable def c314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c314tl c314tr
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c314t⟩
theorem c314tll_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tll.values = true := by
  decide +kernel
theorem c314tlr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tlr.values = true := by
  decide +kernel
theorem c314tl_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c314tll c314tlr (by decide +kernel) c314tll_closed c314tlr_closed
theorem c314trl_closed : every (GhostNGram.checkLocal c314M c314S 1) c314trl.values = true := by
  decide +kernel
theorem c314trr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314trr.values = true := by
  decide +kernel
theorem c314tr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c314trl c314trr (by decide +kernel) c314trl_closed c314trr_closed
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c314tl c314tr (by decide +kernel) c314tl_closed c314tr_closed
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 5276868657
noncomputable def c315t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f3c334330e00c0cf031000c3f0300c0f000f1
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c315t⟩
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 2) c315t.values = true := by
  decide +kernel
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 5404868657
noncomputable def c316tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcfff3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c316tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f37f0d3337ccdf3c7ff1fcc40f1c3c7c0d
noncomputable def c316tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c316tll c316tlr
noncomputable def c316trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c003c00cc03cc38f0e303bc0e0c3bf0e
noncomputable def c316trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0f0c3c0cf003f00fcc0c0c30f0cc0f
noncomputable def c316tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c316trl c316trr
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c316t⟩
theorem c316tll_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tll.values = true := by
  decide +kernel
theorem c316tlr_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tlr.values = true := by
  decide +kernel
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c316tll c316tlr (by decide +kernel) c316tll_closed c316tlr_closed
theorem c316trl_closed : every (GhostNGram.checkLocal c316M c316S 1) c316trl.values = true := by
  decide +kernel
theorem c316trr_closed : every (GhostNGram.checkLocal c316M c316S 1) c316trr.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c316trl c316trr (by decide +kernel) c316trl_closed c316trr_closed
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 5532868657
noncomputable def c317tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3c3c0c7fff0ff3c3f3f00c0f3f330ffcc00c30000c3f030ff0c3f0f0
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c0c0f0cc383f0e00c0cfccd3cf3400f13ccc4ff313c334ffcd
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c317t⟩
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tl.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 2) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 5724868657
noncomputable def c318tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c318tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc37ff1f0340f1fff3c31fcc7cf1
noncomputable def c318tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c318tll c318tlr
noncomputable def c318trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3830e3c38c0ef334fcdff37c0e
noncomputable def c318trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c303c00cc03f00f303
noncomputable def c318tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c318trl c318trr
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c318t⟩
theorem c318tll_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tll.values = true := by
  decide +kernel
theorem c318tlr_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tlr.values = true := by
  decide +kernel
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c318tll c318tlr (by decide +kernel) c318tll_closed c318tlr_closed
theorem c318trl_closed : every (GhostNGram.checkLocal c318M c318S 1) c318trl.values = true := by
  decide +kernel
theorem c318trr_closed : every (GhostNGram.checkLocal c318M c318S 1) c318trr.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c318trl c318trr (by decide +kernel) c318trl_closed c318trr_closed
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 5916868657
noncomputable def c319tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c319tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc4cf1f3c4ff1fcc40f130c7c313cc70f1
noncomputable def c319tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c319tll c319tlr
noncomputable def c319trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3bc0e0c3b30e3f37fcdfc34ccdf334c0e
noncomputable def c319trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c00fc03cc0ff0cc33300cf03330cf333
noncomputable def c319tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c319trl c319trr
noncomputable def c319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c319tl c319tr
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c319t⟩
theorem c319tll_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tll.values = true := by
  decide +kernel
theorem c319tlr_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tlr.values = true := by
  decide +kernel
theorem c319tl_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c319tll c319tlr (by decide +kernel) c319tll_closed c319tlr_closed
theorem c319trl_closed : every (GhostNGram.checkLocal c319M c319S 1) c319trl.values = true := by
  decide +kernel
theorem c319trr_closed : every (GhostNGram.checkLocal c319M c319S 1) c319trr.values = true := by
  decide +kernel
theorem c319tr_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c319trl c319trr (by decide +kernel) c319trl_closed c319trr_closed
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c319tl c319tr (by decide +kernel) c319tl_closed c319tr_closed
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 6044868657
noncomputable def c320tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c320tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc38033cc3bc0e0c38f0eff37ccd3f37f0dffc7c0d3334c0e
noncomputable def c320tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c320tll c320tlr
noncomputable def c320trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3fcfff30fcccf3f3cf3f303ccf33fccc33330cfc33cccf0f3
noncomputable def c320trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cccff33f3cf033cf0ffc3c30f303fc0fcc3f0cf
noncomputable def c320tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c320trl c320trr
noncomputable def c320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c320tl c320tr
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c320t⟩
theorem c320tll_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tll.values = true := by
  decide +kernel
theorem c320tlr_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tlr.values = true := by
  decide +kernel
theorem c320tl_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c320tll c320tlr (by decide +kernel) c320tll_closed c320tlr_closed
theorem c320trl_closed : every (GhostNGram.checkLocal c320M c320S 1) c320trl.values = true := by
  decide +kernel
theorem c320trr_closed : every (GhostNGram.checkLocal c320M c320S 1) c320trr.values = true := by
  decide +kernel
theorem c320tr_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c320trl c320trr (by decide +kernel) c320trl_closed c320trr_closed
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c320tl c320tr (by decide +kernel) c320tl_closed c320tr_closed
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 6172868657
noncomputable def c321tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf0003c3f0f0033c3f330000c3f030ff0c3ff30
noncomputable def c321tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff313c0c4fc313ccc430fcfffc0303c0f0f03cfc
noncomputable def c321tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c321tll c321tlr
noncomputable def c321trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffcd3c334fccd3cf34f30d00fc4f00d3f034ff0d
noncomputable def c321trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f00ccc0f330003c00330f038330e0fc380c33
noncomputable def c321tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c321trl c321trr
noncomputable def c321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c321tl c321tr
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c321t⟩
theorem c321tll_closed : every (GhostNGram.checkLocal c321M c321S 2) c321tll.values = true := by
  decide +kernel
theorem c321tlr_closed : every (GhostNGram.checkLocal c321M c321S 2) c321tlr.values = true := by
  decide +kernel
theorem c321tl_closed : every (GhostNGram.checkLocal c321M c321S 2) c321tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c321tll c321tlr (by decide +kernel) c321tll_closed c321tlr_closed
theorem c321trl_closed : every (GhostNGram.checkLocal c321M c321S 2) c321trl.values = true := by
  decide +kernel
theorem c321trr_closed : every (GhostNGram.checkLocal c321M c321S 2) c321trr.values = true := by
  decide +kernel
theorem c321tr_closed : every (GhostNGram.checkLocal c321M c321S 2) c321tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c321trl c321trr (by decide +kernel) c321trl_closed c321trr_closed
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 2) c321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c321tl c321tr (by decide +kernel) c321tl_closed c321tr_closed
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 6236868657
noncomputable def c322tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c322tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc4cf1f3c7f31f3f3ffcf0c40f1
noncomputable def c322tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c322tll c322tlr
noncomputable def c322trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc38c0ef038fcdfc34ccdf337fcd
noncomputable def c322trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c333fc38033c0cf333
noncomputable def c322tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c322trl c322trr
noncomputable def c322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c322tl c322tr
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c322t⟩
theorem c322tll_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tll.values = true := by
  decide +kernel
theorem c322tlr_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tlr.values = true := by
  decide +kernel
theorem c322tl_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c322tll c322tlr (by decide +kernel) c322tll_closed c322tlr_closed
theorem c322trl_closed : every (GhostNGram.checkLocal c322M c322S 1) c322trl.values = true := by
  decide +kernel
theorem c322trr_closed : every (GhostNGram.checkLocal c322M c322S 1) c322trr.values = true := by
  decide +kernel
theorem c322tr_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c322trl c322trr (by decide +kernel) c322trl_closed c322trr_closed
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c322tl c322tr (by decide +kernel) c322tl_closed c322tr_closed
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 6364868657
noncomputable def c323tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c323tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330e3c3bc0eff34c0e0c38ccdf337c0df3c7ff1fc34fcd
noncomputable def c323tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c323tll c323tlr
noncomputable def c323trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fcccf3f3cf3f303cc333ccccc3300cf033f0cf0f3
noncomputable def c323trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3f30f033fc0fc03cc0f0c3f0cf
noncomputable def c323tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c323trl c323trr
noncomputable def c323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c323tl c323tr
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c323t⟩
theorem c323tll_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tll.values = true := by
  decide +kernel
theorem c323tlr_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tlr.values = true := by
  decide +kernel
theorem c323tl_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c323tll c323tlr (by decide +kernel) c323tll_closed c323tlr_closed
theorem c323trl_closed : every (GhostNGram.checkLocal c323M c323S 1) c323trl.values = true := by
  decide +kernel
theorem c323trr_closed : every (GhostNGram.checkLocal c323M c323S 1) c323trr.values = true := by
  decide +kernel
theorem c323tr_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c323trl c323trr (by decide +kernel) c323trl_closed c323trr_closed
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c323tl c323tr (by decide +kernel) c323tl_closed c323tr_closed
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 7708868657
noncomputable def c324tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303c0f0f3fcf0fcfc3fff0fccc3ff30000c3f030ff0c3f0f0
noncomputable def c324tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0e0303cf3cd3ff34330e003c4f0cd3f0c4f3313fcc4fccd
noncomputable def c324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c324tl c324tr
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c324t⟩
theorem c324tl_closed : every (GhostNGram.checkLocal c324M c324S 2) c324tl.values = true := by
  decide +kernel
theorem c324tr_closed : every (GhostNGram.checkLocal c324M c324S 2) c324tr.values = true := by
  decide +kernel
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 2) c324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c324tl c324tr (by decide +kernel) c324tl_closed c324tr_closed
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 8989028657
noncomputable def c325tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c3ff30003c3f0f00f0c3fc30000c03030fc0c3f330
noncomputable def c325tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc310f3f000313c0c43c3cfcfc3fff00c0f030fc
noncomputable def c325tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c325tll c325tlr
noncomputable def c325trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cd3cc34ff0d00334f00d3fcc400f100fc4fc0d
noncomputable def c325trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f0cc383f0e0003c300e3cf34ffcd00c083c0e
noncomputable def c325tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c325trl c325trr
noncomputable def c325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c325tl c325tr
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c325t⟩
theorem c325tll_closed : every (GhostNGram.checkLocal c325M c325S 2) c325tll.values = true := by
  decide +kernel
theorem c325tlr_closed : every (GhostNGram.checkLocal c325M c325S 2) c325tlr.values = true := by
  decide +kernel
theorem c325tl_closed : every (GhostNGram.checkLocal c325M c325S 2) c325tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c325tll c325tlr (by decide +kernel) c325tll_closed c325tlr_closed
theorem c325trl_closed : every (GhostNGram.checkLocal c325M c325S 2) c325trl.values = true := by
  decide +kernel
theorem c325trr_closed : every (GhostNGram.checkLocal c325M c325S 2) c325trr.values = true := by
  decide +kernel
theorem c325tr_closed : every (GhostNGram.checkLocal c325M c325S 2) c325tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c325trl c325trr (by decide +kernel) c325trl_closed c325trr_closed
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 2) c325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c325tl c325tr (by decide +kernel) c325tl_closed c325tr_closed
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 8989188657
noncomputable def c326tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xc538a0405480002810000000ca040698d8a4e4000b162b2e000ac58acb801a716293900028d8acb89a6e38c62c269bc6318b09a6e000e2c000000001802a4a0000600002800048c9a6e01c62c000a8d8acb8
noncomputable def c326tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xd1629d3c069c62c52600003629c5c002806c52634d318c59740002b2c30201a638b1498d34807165d000cc5666c4000315965534d238b2ea400031596150000c53aa64d34806cba934d318b2ea4d348e3165d
noncomputable def c326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682809877) c326tl c326tr
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xc5663188e3100e318b0716006c8b1436280018000), (unpackWindows 6 3 5 0x699a69015200180028000), c326t⟩
theorem c326tl_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tl.values = true := by
  decide +kernel
theorem c326tr_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tr.values = true := by
  decide +kernel
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 2) c326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682809877) c326tl c326tr (by decide +kernel) c326tl_closed c326tr_closed
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 8989828657
noncomputable def c327tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f03c3cfcfc3f0f0ff3c3fff0fccc03c30ff0c3f030000c03030030c3ff30
noncomputable def c327tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc380c0f00c08f3cd3ff34330e3c33400f100334f3313c0c4fc313fcc4fccd
noncomputable def c327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c327tl c327tr
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c327t⟩
theorem c327tl_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tl.values = true := by
  decide +kernel
theorem c327tr_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tr.values = true := by
  decide +kernel
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 2) c327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c327tl c327tr (by decide +kernel) c327tl_closed c327tr_closed
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part150
