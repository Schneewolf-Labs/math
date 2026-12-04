import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part076
noncomputable def c899M : Machine 4 := unpackMachine4 792175287
noncomputable def c899tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3310ccc400310c0c7303133300300c00000c00030300330c
noncomputable def c899tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f3333cc0cce33338c033033c800cecc037330d003c8c0ce
noncomputable def c899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209713) c899tl c899tr
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c899t⟩
theorem c899tl_closed : every (GhostNGram.checkLocal c899M c899S 2) c899tl.values = true := by
  decide +kernel
theorem c899tr_closed : every (GhostNGram.checkLocal c899M c899S 2) c899tr.values = true := by
  decide +kernel
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 2) c899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209713) c899tl c899tr (by decide +kernel) c899tl_closed c899tr_closed
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 792191287
noncomputable def c900tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc33100cc70331c00c7f30c000c73031ccc33300c0cc3330000000030000c030f30c
noncomputable def c900tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3330df0c34330dc0c37300d00c34c30d30034000dc0034f3310ccc73331fccc7c00d
noncomputable def c900tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246577) c900tll c900tlr
noncomputable def c900trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcf20f3cb3cf2333c80cf2c33cbccf2303c800f2c03cb0032fcc340032300cbc0f2
noncomputable def c900trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccf3f03ccccf3300ccfcceff338c0f30f338cccef33380cce3033bc0cec333b3cce
noncomputable def c900tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261362) c900trl c900trr
noncomputable def c900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62221) c900tl c900tr
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c900t⟩
theorem c900tll_closed : every (GhostNGram.checkLocal c900M c900S 2) c900tll.values = true := by
  decide +kernel
theorem c900tlr_closed : every (GhostNGram.checkLocal c900M c900S 2) c900tlr.values = true := by
  decide +kernel
theorem c900tl_closed : every (GhostNGram.checkLocal c900M c900S 2) c900tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246577) c900tll c900tlr (by decide +kernel) c900tll_closed c900tlr_closed
theorem c900trl_closed : every (GhostNGram.checkLocal c900M c900S 2) c900trl.values = true := by
  decide +kernel
theorem c900trr_closed : every (GhostNGram.checkLocal c900M c900S 2) c900trr.values = true := by
  decide +kernel
theorem c900tr_closed : every (GhostNGram.checkLocal c900M c900S 2) c900tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261362) c900trl c900trr (by decide +kernel) c900trl_closed c900trr_closed
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 2) c900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62221) c900tl c900tr (by decide +kernel) c900tl_closed c900tr_closed
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 792199287
noncomputable def c901tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300d00cc43331cccc4003100000300c0cc333031
noncomputable def c901tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333ccc033303cc0cce003c80cf230338ccce
noncomputable def c901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c901tl c901tr
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c901t⟩
theorem c901tl_closed : every (GhostNGram.checkLocal c901M c901S 2) c901tl.values = true := by
  decide +kernel
theorem c901tr_closed : every (GhostNGram.checkLocal c901M c901S 2) c901tr.values = true := by
  decide +kernel
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 2) c901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c901tl c901tr (by decide +kernel) c901tl_closed c901tr_closed
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 792215287
noncomputable def c902tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c33f0cf03030ccc3000cc030c000003000f000c0c
noncomputable def c902tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc034c0d33c4ff100373313cc7c31c0c4c310cc7f31
noncomputable def c902tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c902tll c902tlr
noncomputable def c902trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33b0cec3c8cf2f3c8ccd3f34f0d0c3730dfc340f2
noncomputable def c902trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfcf33303cf0f300cf033f3383cecf38333
noncomputable def c902tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c902trl c902trr
noncomputable def c902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c902tl c902tr
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c902t⟩
theorem c902tll_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tll.values = true := by
  decide +kernel
theorem c902tlr_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tlr.values = true := by
  decide +kernel
theorem c902tl_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c902tll c902tlr (by decide +kernel) c902tll_closed c902tlr_closed
theorem c902trl_closed : every (GhostNGram.checkLocal c902M c902S 1) c902trl.values = true := by
  decide +kernel
theorem c902trr_closed : every (GhostNGram.checkLocal c902M c902S 1) c902trr.values = true := by
  decide +kernel
theorem c902tr_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c902trl c902trr (by decide +kernel) c902trl_closed c902trr_closed
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 1) c902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c902tl c902tr (by decide +kernel) c902tl_closed c902tr_closed
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 792223287
noncomputable def c903tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3100c703130c4f0c0000c0cf033f0c
noncomputable def c903tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d003700d3034cf1ccc4f31fcc4ff1
noncomputable def c903tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c903tll c903tlr
noncomputable def c903trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf203cb0f233c8ccdcc34f0dfc34fcd
noncomputable def c903trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3c0cf333c3cc3cec338ccef33b3ce
noncomputable def c903tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c903trl c903trr
noncomputable def c903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c903tl c903tr
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c903t⟩
theorem c903tll_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tll.values = true := by
  decide +kernel
theorem c903tlr_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tlr.values = true := by
  decide +kernel
theorem c903tl_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c903tll c903tlr (by decide +kernel) c903tll_closed c903tlr_closed
theorem c903trl_closed : every (GhostNGram.checkLocal c903M c903S 1) c903trl.values = true := by
  decide +kernel
theorem c903trr_closed : every (GhostNGram.checkLocal c903M c903S 1) c903trr.values = true := by
  decide +kernel
theorem c903tr_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c903trl c903trr (by decide +kernel) c903trl_closed c903trr_closed
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 1) c903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c903tl c903tr (by decide +kernel) c903tl_closed c903tr_closed
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 792231287
noncomputable def c904tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc31f0c40313c33f0cc0c7f003033c000000c003c03c0c
noncomputable def c904tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc34f0d3037c0d0c34ff10037f31ccc4f3133c700d
noncomputable def c904tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c904tll c904tlr
noncomputable def c904trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300e303bcf2c3c8cf20038c32f0c80323334fcdc0c80f2
noncomputable def c904trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cf3f3cf3b033ccccccef3380ce0c3b30ec3383ce
noncomputable def c904tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c904trl c904trr
noncomputable def c904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c904tl c904tr
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c904t⟩
theorem c904tll_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tll.values = true := by
  decide +kernel
theorem c904tlr_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tlr.values = true := by
  decide +kernel
theorem c904tl_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c904tll c904tlr (by decide +kernel) c904tll_closed c904tlr_closed
theorem c904trl_closed : every (GhostNGram.checkLocal c904M c904S 1) c904trl.values = true := by
  decide +kernel
theorem c904trr_closed : every (GhostNGram.checkLocal c904M c904S 1) c904trr.values = true := by
  decide +kernel
theorem c904tr_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c904trl c904trr (by decide +kernel) c904trl_closed c904trr_closed
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 1) c904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c904tl c904tr (by decide +kernel) c904tl_closed c904tr_closed
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 792255287
noncomputable def c905tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3331cccc40031cc0c403313f300300c00000f0003c300330c
noncomputable def c905tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f3333cc0cce33338c033003c80cf2cc0f4333dcccf4c0ce
noncomputable def c905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c905tl c905tr
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c905t⟩
theorem c905tl_closed : every (GhostNGram.checkLocal c905M c905S 2) c905tl.values = true := by
  decide +kernel
theorem c905tr_closed : every (GhostNGram.checkLocal c905M c905S 2) c905tr.values = true := by
  decide +kernel
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 2) c905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c905tl c905tr (by decide +kernel) c905tl_closed c905tr_closed
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 792263287
noncomputable def c906tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc703130c7c313c33f0c0000c0cf030031
noncomputable def c906tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf4c3df0f433df3c4ff13cc7f3133c7ff1
noncomputable def c906tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c906tll c906tlr
noncomputable def c906trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33b0f233cbcf23ff7ffdfcf4cfdf3f40f2
noncomputable def c906trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf033cccf0f3cf38fce333bcce0f3bfce
noncomputable def c906tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c906trl c906trr
noncomputable def c906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c906tl c906tr
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c906t⟩
theorem c906tll_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tll.values = true := by
  decide +kernel
theorem c906tlr_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tlr.values = true := by
  decide +kernel
theorem c906tl_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c906tll c906tlr (by decide +kernel) c906tll_closed c906tlr_closed
theorem c906trl_closed : every (GhostNGram.checkLocal c906M c906S 1) c906trl.values = true := by
  decide +kernel
theorem c906trr_closed : every (GhostNGram.checkLocal c906M c906S 1) c906trr.values = true := by
  decide +kernel
theorem c906tr_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c906trl c906trr (by decide +kernel) c906trl_closed c906trr_closed
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 1) c906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c906tl c906tr (by decide +kernel) c906tl_closed c906tr_closed
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 792271287
noncomputable def c907tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3331cccc73031fcc30003100cc7f00c0cc30300c00003f0003c030f30c
noncomputable def c907tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccf4f0320ccf7333d3ccf4033d30cf4f03dfccc7303dfc0f7c33d
noncomputable def c907tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c907tll c907tlr
noncomputable def c907trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3033bc0cecf3c8fcf2ff3cbf0f2033cb30f2003c830f23c3c83cf2
noncomputable def c907trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333cfccf3f00ccc0f3f03ccfcceff3383cce3333bcccecf338c033
noncomputable def c907tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c907trl c907trr
noncomputable def c907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c907tl c907tr
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c907t⟩
theorem c907tll_closed : every (GhostNGram.checkLocal c907M c907S 2) c907tll.values = true := by
  decide +kernel
theorem c907tlr_closed : every (GhostNGram.checkLocal c907M c907S 2) c907tlr.values = true := by
  decide +kernel
theorem c907tl_closed : every (GhostNGram.checkLocal c907M c907S 2) c907tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c907tll c907tlr (by decide +kernel) c907tll_closed c907tlr_closed
theorem c907trl_closed : every (GhostNGram.checkLocal c907M c907S 2) c907trl.values = true := by
  decide +kernel
theorem c907trr_closed : every (GhostNGram.checkLocal c907M c907S 2) c907trr.values = true := by
  decide +kernel
theorem c907tr_closed : every (GhostNGram.checkLocal c907M c907S 2) c907tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c907trl c907trr (by decide +kernel) c907trl_closed c907trr_closed
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 2) c907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c907tl c907tr (by decide +kernel) c907tl_closed c907tr_closed
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 792279287
noncomputable def c908tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f33dcccf4f33dfc0f73331cc0f4333d00cc73031fc0c4330c00000300c000c43331
noncomputable def c908tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf3333ccfcf33c3cff033303cff0f3300cc0cce33338f0ce033c8c0cefc338f033
noncomputable def c908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c908tl c908tr
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3300), c908t⟩
theorem c908tl_closed : every (GhostNGram.checkLocal c908M c908S 2) c908tl.values = true := by
  decide +kernel
theorem c908tr_closed : every (GhostNGram.checkLocal c908M c908S 2) c908tr.values = true := by
  decide +kernel
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 2) c908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c908tl c908tr (by decide +kernel) c908tl_closed c908tr_closed
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 792303287
noncomputable def c909tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc3f73f3d303f7303d0cfc43ff1cccf43331cc0c403310fc3000000c030330c000c40f31
noncomputable def c909tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcff3333ccc3f3300cc0cce03f38c0f3033cb3ffd003cb33fdcf3f4c3fd33ff4c0ce
noncomputable def c909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c909tl c909tr
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c909t⟩
theorem c909tl_closed : every (GhostNGram.checkLocal c909M c909S 2) c909tl.values = true := by
  decide +kernel
theorem c909tr_closed : every (GhostNGram.checkLocal c909M c909S 2) c909tr.values = true := by
  decide +kernel
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 2) c909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c909tl c909tr (by decide +kernel) c909tl_closed c909tr_closed
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 792311287
noncomputable def c910tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4031c0c4f0c0000c0cf033f0c
noncomputable def c910tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf4c3d0cf4cf1ccc4f31fcc4ff1
noncomputable def c910tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c910tll c910tlr
noncomputable def c910trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x338cf2f3c80f2fcf4cfd3ff70f2
noncomputable def c910trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf333c3cf3ce333bcce0f3b033
noncomputable def c910tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c910trl c910trr
noncomputable def c910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c910tl c910tr
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c910t⟩
theorem c910tll_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tll.values = true := by
  decide +kernel
theorem c910tlr_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tlr.values = true := by
  decide +kernel
theorem c910tl_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c910tll c910tlr (by decide +kernel) c910tll_closed c910tlr_closed
theorem c910trl_closed : every (GhostNGram.checkLocal c910M c910S 1) c910trl.values = true := by
  decide +kernel
theorem c910trr_closed : every (GhostNGram.checkLocal c910M c910S 1) c910trr.values = true := by
  decide +kernel
theorem c910tr_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c910trl c910trr (by decide +kernel) c910trl_closed c910trr_closed
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 1) c910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c910tl c910tr (by decide +kernel) c910tl_closed c910tr_closed
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 795375287
noncomputable def c911tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33300f0c003300c0c000000c0000030030c0
noncomputable def c911tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc7303100cc400313f300300c0cc303031
noncomputable def c911tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15552) c911tll c911tlr
noncomputable def c911tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333ccc033303cc0cce00338c0ce3333800f20cccb3332ccc37300d00c34330d00cc80cf2
noncomputable def c911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209713) c911tl c911tr
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c911t⟩
theorem c911tll_closed : every (GhostNGram.checkLocal c911M c911S 2) c911tll.values = true := by
  decide +kernel
theorem c911tlr_closed : every (GhostNGram.checkLocal c911M c911S 2) c911tlr.values = true := by
  decide +kernel
theorem c911tl_closed : every (GhostNGram.checkLocal c911M c911S 2) c911tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15552) c911tll c911tlr (by decide +kernel) c911tll_closed c911tlr_closed
theorem c911tr_closed : every (GhostNGram.checkLocal c911M c911S 2) c911tr.values = true := by
  decide +kernel
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 2) c911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209713) c911tl c911tr (by decide +kernel) c911tl_closed c911tr_closed
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 795391287
noncomputable def c912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330d3c3703130c430d3033c0c0000cc0f300031
noncomputable def c912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cec0cccf2f3c80cefcc80f20ccb3323ccb0f2
noncomputable def c912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c912tl c912tr
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c912t⟩
theorem c912tl_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tl.values = true := by
  decide +kernel
theorem c912tr_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tr.values = true := by
  decide +kernel
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 1) c912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c912tl c912tr (by decide +kernel) c912tl_closed c912tr_closed
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 795399287
noncomputable def c913tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0dfc3430d30c4c0dcc37c0c00c7cc00000cc03033031
noncomputable def c913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f3033b0cec0cf0f233cbf32ccc8f3203cbcf2
noncomputable def c913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c913tl c913tr
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c913t⟩
theorem c913tl_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tl.values = true := by
  decide +kernel
theorem c913tr_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tr.values = true := by
  decide +kernel
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 1) c913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c913tl c913tr (by decide +kernel) c913tl_closed c913tr_closed
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 795415287
noncomputable def c914tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf303f003303c0000030003000f00
noncomputable def c914tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3030ccc30c0cff0000cc033c0c
noncomputable def c914tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4032) c914tlll c914tllr
noncomputable def c914tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3334f0dfc3430d3037c0dcc3400d33c4ff1f0c4031c0c4c313cc700d
noncomputable def c914tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c914tll c914tlr
noncomputable def c914trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccb3323ccbc3200cb03230c8332
noncomputable def c914trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc38c0ef03800ec3c8cf2f3cb00e
noncomputable def c914trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c914trll c914trlr
noncomputable def c914trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf0f30fcf333c0cc33303cf3cef3383cec338f0efc380ce3338033
noncomputable def c914tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c914trl c914trr
noncomputable def c914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c914tl c914tr
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c914t⟩
theorem c914tlll_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tlll.values = true := by
  decide +kernel
theorem c914tllr_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tllr.values = true := by
  decide +kernel
theorem c914tll_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4032) c914tlll c914tllr (by decide +kernel) c914tlll_closed c914tllr_closed
theorem c914tlr_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tlr.values = true := by
  decide +kernel
theorem c914tl_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c914tll c914tlr (by decide +kernel) c914tll_closed c914tlr_closed
theorem c914trll_closed : every (GhostNGram.checkLocal c914M c914S 1) c914trll.values = true := by
  decide +kernel
theorem c914trlr_closed : every (GhostNGram.checkLocal c914M c914S 1) c914trlr.values = true := by
  decide +kernel
theorem c914trl_closed : every (GhostNGram.checkLocal c914M c914S 1) c914trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c914trll c914trlr (by decide +kernel) c914trll_closed c914trlr_closed
theorem c914trr_closed : every (GhostNGram.checkLocal c914M c914S 1) c914trr.values = true := by
  decide +kernel
theorem c914tr_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c914trl c914trr (by decide +kernel) c914trl_closed c914trr_closed
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c914tl c914tr (by decide +kernel) c914tl_closed c914tr_closed
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 795423287
noncomputable def c915tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3031fc30031f033fc03030f0cf303f003303c000000c003c00fc0
noncomputable def c915tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3334fcd3c3430dcc37f0d303400dc034cf1f0c4f313fc7c0d
noncomputable def c915tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c915tll c915tlr
noncomputable def c915trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc038c0ef3cb0f233c800efccb3323ccbc32c0c8c320cc80f2
noncomputable def c915trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cf3f3c0cc3cecf3b33333380cec338f0e0c3b30efc3bcce
noncomputable def c915tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c915trl c915trr
noncomputable def c915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c915tl c915tr
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c915t⟩
theorem c915tll_closed : every (GhostNGram.checkLocal c915M c915S 1) c915tll.values = true := by
  decide +kernel
theorem c915tlr_closed : every (GhostNGram.checkLocal c915M c915S 1) c915tlr.values = true := by
  decide +kernel
theorem c915tl_closed : every (GhostNGram.checkLocal c915M c915S 1) c915tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c915tll c915tlr (by decide +kernel) c915tll_closed c915tlr_closed
theorem c915trl_closed : every (GhostNGram.checkLocal c915M c915S 1) c915trl.values = true := by
  decide +kernel
theorem c915trr_closed : every (GhostNGram.checkLocal c915M c915S 1) c915trr.values = true := by
  decide +kernel
theorem c915tr_closed : every (GhostNGram.checkLocal c915M c915S 1) c915tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c915trl c915trr (by decide +kernel) c915trl_closed c915trr_closed
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 1) c915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c915tl c915tr (by decide +kernel) c915tl_closed c915tr_closed
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 795471287
noncomputable def c916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333d3cf703130c433d3033c0c0000cc0f300031
noncomputable def c916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cec0cccf2f3c80cefcc80f20ccb3323ccb0f2
noncomputable def c916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c916tl c916tr
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c916t⟩
theorem c916tl_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tl.values = true := by
  decide +kernel
theorem c916tr_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tr.values = true := by
  decide +kernel
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 1) c916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c916tl c916tr (by decide +kernel) c916tl_closed c916tr_closed
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 795479287
noncomputable def c917tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8a040768005c705c520000a04ee58000281000fcdf31200039792c58000000004000038002714000fbdf3120003cb92c58
noncomputable def c917tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x114e08155f37bdf105565e6f7c4155cb9bdf1055602f3724155f25cdc90001c962a740006f98a9d000e02e2ad4155ef7bdf1
noncomputable def c917tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1053743384725) c917tll c917tlr
noncomputable def c917trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe02f1ae800af37be2e002a5e6f8b800acb9be2e01dc00178b807a9792e2e0001c958e080004b92b1eaae2001789800aef7be2e
noncomputable def c917trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2bcdf178c00a97925e3002b2e4978c00aef7c5e3aae2000120c077000058b000fc9725580006f7c9560001cdf255807a80055e3
noncomputable def c917tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1053744154950) c917trl c917trr
noncomputable def c917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 116990850) c917tl c917tr
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x737cdef9c97005e4b9b2f37cdef7bdcb922f2400140010000), (unpackWindows 7 3 5 0x3d400ad57101dc7aac0038000), c917t⟩
theorem c917tll_closed : every (GhostNGram.checkLocal c917M c917S 2) c917tll.values = true := by
  decide +kernel
theorem c917tlr_closed : every (GhostNGram.checkLocal c917M c917S 2) c917tlr.values = true := by
  decide +kernel
theorem c917tl_closed : every (GhostNGram.checkLocal c917M c917S 2) c917tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1053743384725) c917tll c917tlr (by decide +kernel) c917tll_closed c917tlr_closed
theorem c917trl_closed : every (GhostNGram.checkLocal c917M c917S 2) c917trl.values = true := by
  decide +kernel
theorem c917trr_closed : every (GhostNGram.checkLocal c917M c917S 2) c917trr.values = true := by
  decide +kernel
theorem c917tr_closed : every (GhostNGram.checkLocal c917M c917S 2) c917tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1053744154950) c917trl c917trr (by decide +kernel) c917trl_closed c917trr_closed
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 2) c917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 116990850) c917tl c917tr (by decide +kernel) c917tl_closed c917tr_closed
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 795511287
noncomputable def c918tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc30031f033fc03030f0cf303f003303c000000c003c00fc0
noncomputable def c918tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f4ffd3cf433dccf7f3d30f403dc0f4cf130c4f313fc7c3d
noncomputable def c918tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c918tll c918tlr
noncomputable def c918trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc038c0ef3cb0f233c800efccb3323ccbc32c0c8c320cc80f2
noncomputable def c918trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cf3f3c0cc3cecf3b33333380cec338f0e0c3b30efc3bcce
noncomputable def c918tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c918trl c918trr
noncomputable def c918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c918tl c918tr
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c918t⟩
theorem c918tll_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tll.values = true := by
  decide +kernel
theorem c918tlr_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tlr.values = true := by
  decide +kernel
theorem c918tl_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c918tll c918tlr (by decide +kernel) c918tll_closed c918tlr_closed
theorem c918trl_closed : every (GhostNGram.checkLocal c918M c918S 1) c918trl.values = true := by
  decide +kernel
theorem c918trr_closed : every (GhostNGram.checkLocal c918M c918S 1) c918trr.values = true := by
  decide +kernel
theorem c918tr_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c918trl c918trr (by decide +kernel) c918trl_closed c918trr_closed
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 1) c918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c918tl c918tr (by decide +kernel) c918tl_closed c918tr_closed
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 8478567287
noncomputable def c919tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f1cffc4fcf1cfcc4f0f1ccfc40031cc0c4300c000000c000f0333c31
noncomputable def c919tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccc0f0f330cc333333ccccfce0ff38ccce003c8c0ce0cf38c033
noncomputable def c919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c919tl c919tr
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c919t⟩
theorem c919tl_closed : every (GhostNGram.checkLocal c919M c919S 2) c919tl.values = true := by
  decide +kernel
theorem c919tr_closed : every (GhostNGram.checkLocal c919M c919S 2) c919tr.values = true := by
  decide +kernel
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 2) c919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c919tl c919tr (by decide +kernel) c919tl_closed c919tr_closed
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 9758567287
noncomputable def c920tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f1cffc4fcf1cfcc4f0f1ccfc73031030c43c0c00000300c000c73c31
noncomputable def c920tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccc0f0f330cc333333ccccfce0ff38ccce003c8c0ce0cf38c033
noncomputable def c920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c920tl c920tr
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c920t⟩
theorem c920tl_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tl.values = true := by
  decide +kernel
theorem c920tr_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tr.values = true := by
  decide +kernel
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 2) c920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c920tl c920tr (by decide +kernel) c920tl_closed c920tr_closed
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 22558567287
noncomputable def c921tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3c433f13c3c40cf10f3c40031cc0c430cc00000300c0f33030f1
noncomputable def c921tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfccf3f0cccc0f33300fc33ce03f38c0ce003c803f200f38c033
noncomputable def c921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c921tl c921tr
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c921t⟩
theorem c921tl_closed : every (GhostNGram.checkLocal c921M c921S 2) c921tl.values = true := by
  decide +kernel
theorem c921tr_closed : every (GhostNGram.checkLocal c921M c921S 2) c921tr.values = true := by
  decide +kernel
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 2) c921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c921tl c921tr (by decide +kernel) c921tl_closed c921tr_closed
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 820975287
noncomputable def c922tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe5caa1320db00b9740000ee9e5d020db3a79740002802e54e000a3a79538000000004020db0000814000e000a05000380b9740
noncomputable def c922tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4f2a9d100005cba8740004f2ea1d00005caa744f068000281836c5cba1320db4f2e84cb4120000a040000002281
noncomputable def c922tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1022535756) c922tll c922tlr
noncomputable def c922trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x65533823c1b974ed96d06e5d3b6500000114e08f068005b65b41a5cba764f06cf2e9d9b41b3cba766d068005b65
noncomputable def c922trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b683a796bb01e002e5aac0783a796ab6da002e5aedb68000048301e000172d807865d3cb66da1974f2d8078000068b
noncomputable def c922tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1883343183014) c922trl c922trr
noncomputable def c922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1032561289689) c922tl c922tr
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1d3c80b9cba73cb8b974f2a2e5400140010000), (unpackWindows 7 3 5 0x106d9b6800f0b41a78340038000), c922t⟩
theorem c922tll_closed : every (GhostNGram.checkLocal c922M c922S 2) c922tll.values = true := by
  decide +kernel
theorem c922tlr_closed : every (GhostNGram.checkLocal c922M c922S 2) c922tlr.values = true := by
  decide +kernel
theorem c922tl_closed : every (GhostNGram.checkLocal c922M c922S 2) c922tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1022535756) c922tll c922tlr (by decide +kernel) c922tll_closed c922tlr_closed
theorem c922trl_closed : every (GhostNGram.checkLocal c922M c922S 2) c922trl.values = true := by
  decide +kernel
theorem c922trr_closed : every (GhostNGram.checkLocal c922M c922S 2) c922trr.values = true := by
  decide +kernel
theorem c922tr_closed : every (GhostNGram.checkLocal c922M c922S 2) c922tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1883343183014) c922trl c922trr (by decide +kernel) c922trl_closed c922trr_closed
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 2) c922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1032561289689) c922tl c922tr (by decide +kernel) c922tl_closed c922tr_closed
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 821015287
noncomputable def c923tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfcc40031cc0c73c310ff00300c000000c000cf003c0c
noncomputable def c923tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3333ff8c033330ccc0fecffc40f0d003c8ccfe
noncomputable def c923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c923tl c923tr
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c923t⟩
theorem c923tl_closed : every (GhostNGram.checkLocal c923M c923S 2) c923tl.values = true := by
  decide +kernel
theorem c923tr_closed : every (GhostNGram.checkLocal c923M c923S 2) c923tr.values = true := by
  decide +kernel
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 2) c923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c923tl c923tr (by decide +kernel) c923tl_closed c923tr_closed
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 821023287
noncomputable def c924tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfcc73031030c73c310c0303c0c0000033c00ff000031
noncomputable def c924tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3333ff8c033330ccc0fecffc40f0d003c8ccfe
noncomputable def c924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c924tl c924tr
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c924t⟩
theorem c924tl_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tl.values = true := by
  decide +kernel
theorem c924tr_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tr.values = true := by
  decide +kernel
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 2) c924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c924tl c924tr (by decide +kernel) c924tl_closed c924tr_closed
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 821031287
noncomputable def c925tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f31ccfc730310f0300031cf0c433c00ff003c000000030000fc00300c
noncomputable def c925tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330cccf33333f8cffe300cc0c32003c80f0d000340c0d000c8c0fe
noncomputable def c925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c925tl c925tr
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c925t⟩
theorem c925tl_closed : every (GhostNGram.checkLocal c925M c925S 2) c925tl.values = true := by
  decide +kernel
theorem c925tr_closed : every (GhostNGram.checkLocal c925M c925S 2) c925tr.values = true := by
  decide +kernel
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 2) c925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c925tl c925tr (by decide +kernel) c925tl_closed c925tr_closed
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 821055287
noncomputable def c926t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03303cf400f2303f800310000033c00c0333031
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c926t⟩
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 2) c926t.values = true := by
  decide +kernel
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 821111287
noncomputable def c927tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330fd000c7303103cf4300c0000033c00ff003f0c
noncomputable def c927tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff333ff8c03330fccc0fecfff400f2033c8c3fe
noncomputable def c927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209917) c927tl c927tr
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c927t⟩
theorem c927tl_closed : every (GhostNGram.checkLocal c927M c927S 2) c927tl.values = true := by
  decide +kernel
theorem c927tr_closed : every (GhostNGram.checkLocal c927M c927S 2) c927tr.values = true := by
  decide +kernel
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 2) c927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209917) c927tl c927tr (by decide +kernel) c927tl_closed c927tr_closed
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 2104167287
noncomputable def c928tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xee900b56b9000156c4a0400380b56b93b960000a06eeb80b573493920000a0400000022813bae02d5cd0003d5b17143ba402d5cd2ee90000714000000004024e90000714000e0009c524eb80b5734
noncomputable def c928tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x749c001655dd77000595701dc000162dd7716adbca749c000120c07716ad94701dc5ab6f29d270005aa601dc0016ab80003625382bba402d5ae4000004538200005ab6279d2716adbca
noncomputable def c928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2536447366841) c928tl c928tr
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x5ad5b12d5a00140010000), (unpackWindows 11 3 5 0x1775e4eb9dd7bba52748ee93aee749c03b80038000), c928t⟩
theorem c928tl_closed : every (GhostNGram.checkLocal c928M c928S 2) c928tl.values = true := by
  decide +kernel
theorem c928tr_closed : every (GhostNGram.checkLocal c928M c928S 2) c928tr.values = true := by
  decide +kernel
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 2) c928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2536447366841) c928tl c928tr (by decide +kernel) c928tl_closed c928tr_closed
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 5944167287
noncomputable def c929tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3b960000a0690d80b7764a4120000a04eed80b7764000000004000038002714000f76cdc536ed80b7764
noncomputable def c929tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5bb667800000453820000d994e0b6ea00b7cc1000176cca0400380b76b93ba802df30690a00b7cc1
noncomputable def c929tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c929tll c929tlr
noncomputable def c929trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7520000120dd4816f9dd285205be7749db716f9dd285200016e980770005bae01dc5be774a1b716f9dd2
noncomputable def c929trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7520001697ddb70005a5f86dc001697ceea00b783701dc000162f6ea0000817a428000205c07716eda4f
noncomputable def c929tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2287070086275) c929trl c929trr
noncomputable def c929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2012192201638) c929tl c929tr
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x5bddb32dda00140010000), (unpackWindows 13 3 5 0x521bdbb6776e90a6dd43ba90a41d48436e76dc03b80038000), c929t⟩
theorem c929tll_closed : every (GhostNGram.checkLocal c929M c929S 2) c929tll.values = true := by
  decide +kernel
theorem c929tlr_closed : every (GhostNGram.checkLocal c929M c929S 2) c929tlr.values = true := by
  decide +kernel
theorem c929tl_closed : every (GhostNGram.checkLocal c929M c929S 2) c929tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c929tll c929tlr (by decide +kernel) c929tll_closed c929tlr_closed
theorem c929trl_closed : every (GhostNGram.checkLocal c929M c929S 2) c929trl.values = true := by
  decide +kernel
theorem c929trr_closed : every (GhostNGram.checkLocal c929M c929S 2) c929trr.values = true := by
  decide +kernel
theorem c929tr_closed : every (GhostNGram.checkLocal c929M c929S 2) c929tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2287070086275) c929trl c929trr (by decide +kernel) c929trl_closed c929trr_closed
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 2) c929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2012192201638) c929tl c929tr (by decide +kernel) c929tl_closed c929tr_closed
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 9784167287
noncomputable def c930tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc433310fcc403f10ff30003100000300c0cf333031
noncomputable def c930tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f3cc0cf3333cc3cf033f80ffe003c80ff2303f8c033
noncomputable def c930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c930tl c930tr
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c930t⟩
theorem c930tl_closed : every (GhostNGram.checkLocal c930M c930S 2) c930tl.values = true := by
  decide +kernel
theorem c930tr_closed : every (GhostNGram.checkLocal c930M c930S 2) c930tr.values = true := by
  decide +kernel
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 2) c930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c930tl c930tr (by decide +kernel) c930tl_closed c930tr_closed
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 14904167287
noncomputable def c931tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3ba776ddcd26e980b57343ba756ddcd26e9d5b7734000f56c5c50003ddb1714000000004026e98000714000e0009c50ee980b5734
noncomputable def c931tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3ba756ddae4ee980b56b99ba602d5ae4003d5b76b9000156c4a040005db12819b920000a04ee5800028100000008a0400380b56b9
noncomputable def c931tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2674118063924) c931tll c931tlr
noncomputable def c931trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1dc5ab6f3800036ed89e74dc0016a980770005aae00000114e080003625382000f76ddae4ee9ddb76b99ba776ddae400016ad89e
noncomputable def c931trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d3736ed9df01dcdbb671dd3700059d774dc5ab677c077000058b01dcdbb6f39d3736edbce74dc000120c07716ad9c7
noncomputable def c931tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2007652555726) c931trl c931trr
noncomputable def c931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2674109675193) c931tl c931tr
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2edbd5b7016b76c6ad8b6ed2d5a00140010000), (unpackWindows 6 3 5 0x26e99dd374dc03b80038000), c931t⟩
theorem c931tll_closed : every (GhostNGram.checkLocal c931M c931S 2) c931tll.values = true := by
  decide +kernel
theorem c931tlr_closed : every (GhostNGram.checkLocal c931M c931S 2) c931tlr.values = true := by
  decide +kernel
theorem c931tl_closed : every (GhostNGram.checkLocal c931M c931S 2) c931tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2674118063924) c931tll c931tlr (by decide +kernel) c931tll_closed c931tlr_closed
theorem c931trl_closed : every (GhostNGram.checkLocal c931M c931S 2) c931trl.values = true := by
  decide +kernel
theorem c931trr_closed : every (GhostNGram.checkLocal c931M c931S 2) c931trr.values = true := by
  decide +kernel
theorem c931tr_closed : every (GhostNGram.checkLocal c931M c931S 2) c931tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2007652555726) c931trl c931trr (by decide +kernel) c931trl_closed c931trr_closed
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 2) c931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2674109675193) c931tl c931tr (by decide +kernel) c931tl_closed c931tr_closed
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 22584167287
noncomputable def c932tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc730310cfc43fcc00000300c0cf300031
noncomputable def c932tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffcc0ff30ffc0ffe003c80ff2303f8c033
noncomputable def c932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c932tl c932tr
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c932t⟩
theorem c932tl_closed : every (GhostNGram.checkLocal c932M c932S 2) c932tl.values = true := by
  decide +kernel
theorem c932tr_closed : every (GhostNGram.checkLocal c932M c932S 2) c932tr.values = true := by
  decide +kernel
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 2) c932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c932tl c932tr (by decide +kernel) c932tl_closed c932tr_closed
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 2107367287
noncomputable def c933tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cb03130c40f23333ccc0000c0cf030031
noncomputable def c933tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f03fb0fec0ccff2f3c83f2cfcbff2
noncomputable def c933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c933tl c933tr
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c933t⟩
theorem c933tl_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tl.values = true := by
  decide +kernel
theorem c933tr_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tr.values = true := by
  decide +kernel
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 1) c933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c933tl c933tr (by decide +kernel) c933tl_closed c933tr_closed
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 3387367287
noncomputable def c934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cb03130c40f23333ccc0000c0cf030031
noncomputable def c934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f03fb0fec0ccff2f3c83f2cfcbff2
noncomputable def c934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c934tl c934tr
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c934t⟩
theorem c934tl_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tl.values = true := by
  decide +kernel
theorem c934tr_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tr.values = true := by
  decide +kernel
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 1) c934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c934tl c934tr (by decide +kernel) c934tl_closed c934tr_closed
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 5947367287
noncomputable def c935tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cb03130c40f23333ccc0000c0cf030031
noncomputable def c935tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03f0fe00cf0333fcbff2f3c83f2cfc80fe
noncomputable def c935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c935tl c935tr
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c935t⟩
theorem c935tl_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tl.values = true := by
  decide +kernel
theorem c935tr_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tr.values = true := by
  decide +kernel
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 1) c935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c935tl c935tr (by decide +kernel) c935tl_closed c935tr_closed
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 9787367287
noncomputable def c936tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x310c0c4fccc0cf30f3cc0c330f0cc00000300c0f0303ccc
noncomputable def c936tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf200fc8f331cc3c73cf13f0c433313c0c43c31cf0c73331
noncomputable def c936tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208945) c936tll c936tlr
noncomputable def c936trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fe300ccccfe0f3f803fe303f830fe03fc83ff2003f80cfe
noncomputable def c936trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcccff333fc30f3033fc0cf3303fcc0f30cccc00ff003cc30f
noncomputable def c936tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52275) c936trl c936trr
noncomputable def c936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c936tl c936tr
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0x3c3300), c936t⟩
theorem c936tll_closed : every (GhostNGram.checkLocal c936M c936S 2) c936tll.values = true := by
  decide +kernel
theorem c936tlr_closed : every (GhostNGram.checkLocal c936M c936S 2) c936tlr.values = true := by
  decide +kernel
theorem c936tl_closed : every (GhostNGram.checkLocal c936M c936S 2) c936tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208945) c936tll c936tlr (by decide +kernel) c936tll_closed c936tlr_closed
theorem c936trl_closed : every (GhostNGram.checkLocal c936M c936S 2) c936trl.values = true := by
  decide +kernel
theorem c936trr_closed : every (GhostNGram.checkLocal c936M c936S 2) c936trr.values = true := by
  decide +kernel
theorem c936tr_closed : every (GhostNGram.checkLocal c936M c936S 2) c936tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52275) c936trl c936trr (by decide +kernel) c936trl_closed c936trr_closed
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 2) c936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c936tl c936tr (by decide +kernel) c936tl_closed c936tr_closed
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 12347367287
noncomputable def c937tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30313f33fcc00c4ccc0000c0cf033ccc
noncomputable def c937tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8cf2f3c80f2f0c7cf1ffc70f2
noncomputable def c937tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c937tll c937tlr
noncomputable def c937trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffef3f83fecffb0fe3fcbff203f8cfe
noncomputable def c937trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f00fc33cf33c0ccc33f0cff33
noncomputable def c937tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c937trl c937trr
noncomputable def c937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c937tl c937tr
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c937t⟩
theorem c937tll_closed : every (GhostNGram.checkLocal c937M c937S 1) c937tll.values = true := by
  decide +kernel
theorem c937tlr_closed : every (GhostNGram.checkLocal c937M c937S 1) c937tlr.values = true := by
  decide +kernel
theorem c937tl_closed : every (GhostNGram.checkLocal c937M c937S 1) c937tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c937tll c937tlr (by decide +kernel) c937tll_closed c937tlr_closed
theorem c937trl_closed : every (GhostNGram.checkLocal c937M c937S 1) c937trl.values = true := by
  decide +kernel
theorem c937trr_closed : every (GhostNGram.checkLocal c937M c937S 1) c937trr.values = true := by
  decide +kernel
theorem c937tr_closed : every (GhostNGram.checkLocal c937M c937S 1) c937tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c937trl c937trr (by decide +kernel) c937trl_closed c937trr_closed
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 1) c937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c937tl c937tr (by decide +kernel) c937tl_closed c937tr_closed
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 16187367287
noncomputable def c938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cb03130c40f23333ccc0000c0cf030031
noncomputable def c938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f03fb0fec0ccff2f3c83f2cfcbff2
noncomputable def c938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c938tl c938tr
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c938t⟩
theorem c938tl_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tl.values = true := by
  decide +kernel
theorem c938tr_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tr.values = true := by
  decide +kernel
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c938tl c938tr (by decide +kernel) c938tl_closed c938tr_closed
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 18747367287
noncomputable def c939tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30313f33fcc00c4ccc0000c0cf033ccc
noncomputable def c939tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff20fcb3f23fc8cf2f0c40f2c3cbcf2
noncomputable def c939tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c939tll c939tlr
noncomputable def c939trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc333ffbffec0cc3fec3f8cfef3fb3fe
noncomputable def c939trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3ff3ff3fff0ffc0fcc3ff0fccff
noncomputable def c939tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c939trl c939trr
noncomputable def c939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c939tl c939tr
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c939t⟩
theorem c939tll_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tll.values = true := by
  decide +kernel
theorem c939tlr_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tlr.values = true := by
  decide +kernel
theorem c939tl_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c939tll c939tlr (by decide +kernel) c939tll_closed c939tlr_closed
theorem c939trl_closed : every (GhostNGram.checkLocal c939M c939S 1) c939trl.values = true := by
  decide +kernel
theorem c939trr_closed : every (GhostNGram.checkLocal c939M c939S 1) c939trr.values = true := by
  decide +kernel
theorem c939tr_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c939trl c939trr (by decide +kernel) c939trl_closed c939trr_closed
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 1) c939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c939tl c939tr (by decide +kernel) c939tl_closed c939tr_closed
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 22587367287
noncomputable def c940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cbff103cbcf130c4cf13fc40313f33fcc33300003033c0cf333031
noncomputable def c940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0fffffb3fe3ffb033c3fbff203fb3f2f3c83f23fc83fe
noncomputable def c940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c940tl c940tr
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c940t⟩
theorem c940tl_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tl.values = true := by
  decide +kernel
theorem c940tr_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tr.values = true := by
  decide +kernel
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 1) c940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c940tl c940tr (by decide +kernel) c940tl_closed c940tr_closed
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 23867367287
noncomputable def c941tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cb03130c40f23333ccc0000c0cf030031
noncomputable def c941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f03fb0fec0ccff2f3c83f2cfcbff2
noncomputable def c941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c941tl c941tr
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c941t⟩
theorem c941tl_closed : every (GhostNGram.checkLocal c941M c941S 1) c941tl.values = true := by
  decide +kernel
theorem c941tr_closed : every (GhostNGram.checkLocal c941M c941S 1) c941tr.values = true := by
  decide +kernel
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 1) c941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c941tl c941tr (by decide +kernel) c941tl_closed c941tr_closed
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 830575287
noncomputable def c942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8c313337ccdf030031000300c3033031
noncomputable def c942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c3f803333cbcf203fb033
noncomputable def c942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c942tl c942tr
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c942t⟩
theorem c942tl_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tl.values = true := by
  decide +kernel
theorem c942tr_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tr.values = true := by
  decide +kernel
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c942tl c942tr (by decide +kernel) c942tl_closed c942tr_closed
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 830583287
noncomputable def c943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cb00d3337ccd00c70310000c0cf030c31
noncomputable def c943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcf0fe33cbcf203fb033
noncomputable def c943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c943tl c943tr
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c943t⟩
theorem c943tl_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tl.values = true := by
  decide +kernel
theorem c943tr_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tr.values = true := by
  decide +kernel
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c943tl c943tr (by decide +kernel) c943tl_closed c943tr_closed
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 830591287
noncomputable def c944tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcb032333700df037ccd30c4031c0c4c0c0000c00f03000d
noncomputable def c944tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f333cfcf3cfcc0fec3fbcf2c3c8cf2c0fb033
noncomputable def c944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c944tl c944tr
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c944t⟩
theorem c944tl_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tl.values = true := by
  decide +kernel
theorem c944tr_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tr.values = true := by
  decide +kernel
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c944tl c944tr (by decide +kernel) c944tl_closed c944tr_closed
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 830615287
noncomputable def c945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3034ccdc0c7f0c00c4c31cc33c0c0c3300c000000c3030f0c
noncomputable def c945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fcc0f3c3cf3f300cc0fec3f8cf203cb0f2f3cb033
noncomputable def c945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c945tl c945tr
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c945t⟩
theorem c945tl_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tl.values = true := by
  decide +kernel
theorem c945tr_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tr.values = true := by
  decide +kernel
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c945tl c945tr (by decide +kernel) c945tl_closed c945tr_closed
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 830623287
noncomputable def c946tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0d03034330dccfc730f1cf3c73ff1cccc73031cf0c43c0c00000300c000c73f31
noncomputable def c946tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfcc3ff330cccc033330cccf3330ff8c0fe333f8ffcd3f334f3cd003c8cffe
noncomputable def c946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c946tl c946tr
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c946t⟩
theorem c946tl_closed : every (GhostNGram.checkLocal c946M c946S 2) c946tl.values = true := by
  decide +kernel
theorem c946tr_closed : every (GhostNGram.checkLocal c946M c946S 2) c946tr.values = true := by
  decide +kernel
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 2) c946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c946tl c946tr (by decide +kernel) c946tl_closed c946tr_closed
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 830655287
noncomputable def c947tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf230c4cfdf3f40310000c0cf033031
noncomputable def c947tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcf0fe33cbcf203fb033
noncomputable def c947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c947tl c947tr
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c947t⟩
theorem c947tl_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tl.values = true := by
  decide +kernel
theorem c947tr_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tr.values = true := by
  decide +kernel
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c947tl c947tr (by decide +kernel) c947tl_closed c947tr_closed
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 852975287
noncomputable def c948tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc033f00c303cc00c033000003000f000f00
noncomputable def c948tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf31fcc703130c7c313c33f0cf03030ccc30031
noncomputable def c948tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c948tll c948tlr
noncomputable def c948trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3c8f3203cb0f23c37f0dc034c0df034c32
noncomputable def c948trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cf0330ccf333333bcce3c380cec338033
noncomputable def c948tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c948trl c948trr
noncomputable def c948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c948tl c948tr
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c948t⟩
theorem c948tll_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tll.values = true := by
  decide +kernel
theorem c948tlr_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tlr.values = true := by
  decide +kernel
theorem c948tl_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c948tll c948tlr (by decide +kernel) c948tll_closed c948tlr_closed
theorem c948trl_closed : every (GhostNGram.checkLocal c948M c948S 1) c948trl.values = true := by
  decide +kernel
theorem c948trr_closed : every (GhostNGram.checkLocal c948M c948S 1) c948trr.values = true := by
  decide +kernel
theorem c948tr_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c948trl c948trr (by decide +kernel) c948trl_closed c948trr_closed
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 1) c948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c948tl c948tr (by decide +kernel) c948tl_closed c948tr_closed
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 856175287
noncomputable def c949tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0cf0300c0c303cc00c033000003000f003f00
noncomputable def c949tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x373313cc7f3130c7c31fc30031c0c4331
noncomputable def c949tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c949tll c949tlr
noncomputable def c949trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c8c323cc80f2cc34f0d3037c0d0c37f0d
noncomputable def c949trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cfccec0cf333033b0cef3c8c0e3c38cce
noncomputable def c949tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c949trl c949trr
noncomputable def c949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c949tl c949tr
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c949t⟩
theorem c949tll_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tll.values = true := by
  decide +kernel
theorem c949tlr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tlr.values = true := by
  decide +kernel
theorem c949tl_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c949tll c949tlr (by decide +kernel) c949tll_closed c949tlr_closed
theorem c949trl_closed : every (GhostNGram.checkLocal c949M c949S 1) c949trl.values = true := by
  decide +kernel
theorem c949trr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949trr.values = true := by
  decide +kernel
theorem c949tr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c949trl c949trr (by decide +kernel) c949trl_closed c949trr_closed
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c949tl c949tr (by decide +kernel) c949tl_closed c949tr_closed
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 859375287
noncomputable def c950tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3033c0c33000c0c303cc03c00300cc00c000003000f003f00
noncomputable def c950tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03430dc037f310034c0dccc7c310cc7031fc3003130c4f31
noncomputable def c950tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c950tll c950tlr
noncomputable def c950trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cbcf203c8f32fccb0f20cc8c32f0c80323c37f0dc0cb332
noncomputable def c950trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcccf0f3f33b0ce333b033fc3b30e3c3bc0ec038c0e0c380ce
noncomputable def c950tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c950trl c950trr
noncomputable def c950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c950tl c950tr
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c950t⟩
theorem c950tll_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tll.values = true := by
  decide +kernel
theorem c950tlr_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tlr.values = true := by
  decide +kernel
theorem c950tl_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c950tll c950tlr (by decide +kernel) c950tll_closed c950tlr_closed
theorem c950trl_closed : every (GhostNGram.checkLocal c950M c950S 1) c950trl.values = true := by
  decide +kernel
theorem c950trr_closed : every (GhostNGram.checkLocal c950M c950S 1) c950trr.values = true := by
  decide +kernel
theorem c950tr_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c950trl c950trr (by decide +kernel) c950trl_closed c950trr_closed
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c950tl c950tr (by decide +kernel) c950tl_closed c950tr_closed
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 862575287
noncomputable def c951tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33032003c8300d0c0c73031cc034f00cfc030f00000000c0000c0300031
noncomputable def c951tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cccff33300ccc3333ccccfc0ce300cc00ce3c3cbf0f23033bc033
noncomputable def c951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c951tl c951tr
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c951t⟩
theorem c951tl_closed : every (GhostNGram.checkLocal c951M c951S 2) c951tl.values = true := by
  decide +kernel
theorem c951tr_closed : every (GhostNGram.checkLocal c951M c951S 2) c951tr.values = true := by
  decide +kernel
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 2) c951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c951tl c951tr (by decide +kernel) c951tl_closed c951tr_closed
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 833815287
noncomputable def c952tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c7c0c00c700c0003c000030c0c
noncomputable def c952tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfcf200cf0f2f034c3203c8cf2
noncomputable def c952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c952tl c952tr
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c952t⟩
theorem c952tl_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tl.values = true := by
  decide +kernel
theorem c952tr_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tr.values = true := by
  decide +kernel
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 1) c952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c952tl c952tr (by decide +kernel) c952tl_closed c952tr_closed
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 853023287
noncomputable def c953tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3033cc0003300ccc00f000003c000c03f00
noncomputable def c953tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc034c31f0c400dfc300310c3330c3c33031
noncomputable def c953tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c953tll c953tlr
noncomputable def c953trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303b0f233cbcf230c8f32f034f0dfc340f2
noncomputable def c953trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc333cccc0f3f338033033b0ce333b033
noncomputable def c953tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c953trl c953trr
noncomputable def c953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c953tl c953tr
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c953t⟩
theorem c953tll_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tll.values = true := by
  decide +kernel
theorem c953tlr_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tlr.values = true := by
  decide +kernel
theorem c953tl_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c953tll c953tlr (by decide +kernel) c953tll_closed c953tlr_closed
theorem c953trl_closed : every (GhostNGram.checkLocal c953M c953S 1) c953trl.values = true := by
  decide +kernel
theorem c953trr_closed : every (GhostNGram.checkLocal c953M c953S 1) c953trr.values = true := by
  decide +kernel
theorem c953tr_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c953trl c953trr (by decide +kernel) c953trl_closed c953trr_closed
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 1) c953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c953tl c953tr (by decide +kernel) c953tl_closed c953tr_closed
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 856223287
noncomputable def c954tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31f030f0cfc33cc00003c00fc00c0c
noncomputable def c954tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dfcc400dc03733130c7c310cc4f31
noncomputable def c954tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c954tll c954tlr
noncomputable def c954trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf23cc80f2c3cbf0d0c3730d3c34c32
noncomputable def c954trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3f33b033cccf0ce3038f0e0338cce
noncomputable def c954tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c954trl c954trr
noncomputable def c954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c954tl c954tr
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c954t⟩
theorem c954tll_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tll.values = true := by
  decide +kernel
theorem c954tlr_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tlr.values = true := by
  decide +kernel
theorem c954tl_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c954tll c954tlr (by decide +kernel) c954tll_closed c954tlr_closed
theorem c954trl_closed : every (GhostNGram.checkLocal c954M c954S 1) c954trl.values = true := by
  decide +kernel
theorem c954trr_closed : every (GhostNGram.checkLocal c954M c954S 1) c954trr.values = true := by
  decide +kernel
theorem c954tr_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c954trl c954trr (by decide +kernel) c954trl_closed c954trr_closed
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 1) c954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c954tl c954tr (by decide +kernel) c954tl_closed c954tr_closed
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 859423287
noncomputable def c955tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc300313033c0c3c33f003303c000000c003c03cc0
noncomputable def c955tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb032cc34f0dfc34c0df03400d30c7c31c03430d
noncomputable def c955tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c955tll c955tlr
noncomputable def c955trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc038c0e33cbcf2003bf3203cb332f0c83323ccb0f2
noncomputable def c955trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333c3ccccef33b033fc380ce0c3b30e3c3b0ce
noncomputable def c955tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c955trl c955trr
noncomputable def c955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c955tl c955tr
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c955t⟩
theorem c955tll_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tll.values = true := by
  decide +kernel
theorem c955tlr_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tlr.values = true := by
  decide +kernel
theorem c955tl_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c955tll c955tlr (by decide +kernel) c955tll_closed c955tlr_closed
theorem c955trl_closed : every (GhostNGram.checkLocal c955M c955S 1) c955trl.values = true := by
  decide +kernel
theorem c955trr_closed : every (GhostNGram.checkLocal c955M c955S 1) c955trr.values = true := by
  decide +kernel
theorem c955tr_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c955trl c955trr (by decide +kernel) c955trl_closed c955trr_closed
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c955tl c955tr (by decide +kernel) c955tl_closed c955tr_closed
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 853031287
noncomputable def c956tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc030c0cfc03cc00030300cc00c000003000f000f00
noncomputable def c956tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3037c0df0c400dc034031c0c4f0c0c3330cfc30c31
noncomputable def c956tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c956tll c956tlr
noncomputable def c956trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3b00ec3c8cf2f3cbc323ccb032fc3403230c80f2
noncomputable def c956trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f3c0cc333ccccccef3380cef038f0ec338033
noncomputable def c956tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c956trl c956trr
noncomputable def c956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c956tl c956tr
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c956t⟩
theorem c956tll_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tll.values = true := by
  decide +kernel
theorem c956tlr_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tlr.values = true := by
  decide +kernel
theorem c956tl_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c956tll c956tlr (by decide +kernel) c956tll_closed c956tlr_closed
theorem c956trl_closed : every (GhostNGram.checkLocal c956M c956S 1) c956trl.values = true := by
  decide +kernel
theorem c956trr_closed : every (GhostNGram.checkLocal c956M c956S 1) c956trr.values = true := by
  decide +kernel
theorem c956tr_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c956trl c956trr (by decide +kernel) c956trl_closed c956trr_closed
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 1) c956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c956tl c956tr (by decide +kernel) c956tl_closed c956tr_closed
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 856231287
noncomputable def c957tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0c00c4c0cf030f0c3c03f000000c00f003cc0
noncomputable def c957tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d0c3400dc034c0dccc4f3130c7c310cc7f31
noncomputable def c957tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c957tll c957tlr
noncomputable def c957trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3c8f3203cb0f2c0c8c323c37f0d00cbc32
noncomputable def c957trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333c3ccccef33b0333c380cec038c0ef03b0ce
noncomputable def c957tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c957trl c957trr
noncomputable def c957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c957tl c957tr
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c957t⟩
theorem c957tll_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tll.values = true := by
  decide +kernel
theorem c957tlr_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tlr.values = true := by
  decide +kernel
theorem c957tl_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c957tll c957tlr (by decide +kernel) c957tll_closed c957tlr_closed
theorem c957trl_closed : every (GhostNGram.checkLocal c957M c957S 1) c957trl.values = true := by
  decide +kernel
theorem c957trr_closed : every (GhostNGram.checkLocal c957M c957S 1) c957trr.values = true := by
  decide +kernel
theorem c957tr_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c957trl c957trr (by decide +kernel) c957trl_closed c957trr_closed
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 1) c957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c957tl c957tr (by decide +kernel) c957tl_closed c957tr_closed
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 885031287
noncomputable def c958tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b12000a074003a9ce740000ee739d000000002281000e284d4c0003c26a740000000004018938000100000e0009850003cd4e740
noncomputable def c958tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d8000122c00029d03820000e740e0807600509a63b120000e0800000453820001353a07400029ce81d0000e73a0740004d50382
noncomputable def c958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 69642269) c958tl c958tr
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x14260141ce729ce9a9d09a80010000), (unpackWindows 4 3 5 0x1d876240038000), c958t⟩
theorem c958tl_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tl.values = true := by
  decide +kernel
theorem c958tr_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tr.values = true := by
  decide +kernel
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 2) c958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 69642269) c958tl c958tr (by decide +kernel) c958tl_closed c958tr_closed
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 891431287
noncomputable def c959tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33032000c4300dcc034f00c00000f0000c033f00c
noncomputable def c959tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c033300fbc03e300cff0f20c3cb30f23c3c8003e
noncomputable def c959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c959tl c959tr
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c959t⟩
theorem c959tl_closed : every (GhostNGram.checkLocal c959M c959S 2) c959tl.values = true := by
  decide +kernel
theorem c959tr_closed : every (GhostNGram.checkLocal c959M c959S 2) c959tr.values = true := by
  decide +kernel
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 2) c959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c959tl c959tr (by decide +kernel) c959tl_closed c959tr_closed
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 2113839287
noncomputable def c960tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300dcc0340031300c7c0310c030f00c0000300003c003f00c
noncomputable def c960tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf003fc0330003cc00f3c3cbf0f2003c830f2cc3c8c033
noncomputable def c960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c960tl c960tr
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c960t⟩
theorem c960tl_closed : every (GhostNGram.checkLocal c960M c960S 2) c960tl.values = true := by
  decide +kernel
theorem c960tr_closed : every (GhostNGram.checkLocal c960M c960S 2) c960tr.values = true := by
  decide +kernel
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 2) c960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c960tl c960tr (by decide +kernel) c960tl_closed c960tr_closed
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 8513839287
noncomputable def c961tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3cad87408376000a56009aaad8538026b2b614e00038ad8740000e000a050003db02814000000004020d380001000000ab6040009a8ad8538
noncomputable def c961tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4db0ab553c1a014adb40005b022813c1a000ac740005b0eb1d8376a94a5620ddca529588376014a5620dde1529588376294a5600000002281
noncomputable def c961tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2258577172824) c961tll c961tlr
noncomputable def c961trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf068a56de23c1aa95b788004db0eada3c1a015b788f06e156de23c1a0000e0800000453823c1a294adb4f06aa52b6d3c1b294adb40006045382
noncomputable def c961trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1e1295b0dc0780056c3701e0295b0dc0782a56c3701e0ab61a2c0784ad868b0001875920c078000068b01e02b61a2c0006156c27
noncomputable def c961tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1032614931938) c961trl c961trr
noncomputable def c961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1032639032173) c961tl c961tr
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 5 0x256c2ad815b1295952b0a56c2ac015a5292a5214a585480295b0eb6156c080010000), (unpackWindows 5 3 5 0xf03c1a00240038000), c961t⟩
theorem c961tll_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tll.values = true := by
  decide +kernel
theorem c961tlr_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tlr.values = true := by
  decide +kernel
theorem c961tl_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2258577172824) c961tll c961tlr (by decide +kernel) c961tll_closed c961tlr_closed
theorem c961trl_closed : every (GhostNGram.checkLocal c961M c961S 2) c961trl.values = true := by
  decide +kernel
theorem c961trr_closed : every (GhostNGram.checkLocal c961M c961S 2) c961trr.values = true := by
  decide +kernel
theorem c961tr_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1032614931938) c961trl c961trr (by decide +kernel) c961trl_closed c961trr_closed
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 2) c961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1032639032173) c961tl c961tr (by decide +kernel) c961tl_closed c961tr_closed
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 11073839287
noncomputable def c962t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3003cc0330003c00f20c0cb3032000cf300d00034300d0c03000000c000f000000c40032
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xcc3300), c962t⟩
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 2) c962t.values = true := by
  decide +kernel
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part076
