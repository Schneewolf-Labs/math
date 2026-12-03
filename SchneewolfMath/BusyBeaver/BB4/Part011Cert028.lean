import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part011
noncomputable def c874M : Machine 4 := unpackMachine4 1025913247
noncomputable def c874tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300f400fd03c043fcc00004003d0cf3030cc00f3003c000000300003f000fcc
noncomputable def c874tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff30ffcc03f3003cc30f30cfcc003200fc80ffd00ff4c3fd33ff40ff2
noncomputable def c874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c874tl c874tr
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c874t⟩
theorem c874tl_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tl.values = true := by
  decide +kernel
theorem c874tr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tr.values = true := by
  decide +kernel
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 2) c874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c874tl c874tr (by decide +kernel) c874tl_closed c874tr_closed
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 1029113267
noncomputable def c875tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc30303c0cf00fc03c000c00000c000c00cc0
noncomputable def c875tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33013c04001c0043010f333cc3c300cc3330fcc
noncomputable def c875tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c875tll c875tlr
noncomputable def c875trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfcb33203cb0f200cb032c0f433dccf4332
noncomputable def c875trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cf3ce03cf0f3033b0cec03830ecc383ce
noncomputable def c875tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c875trl c875trr
noncomputable def c875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c875tl c875tr
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c875t⟩
theorem c875tll_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tll.values = true := by
  decide +kernel
theorem c875tlr_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tlr.values = true := by
  decide +kernel
theorem c875tl_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c875tll c875tlr (by decide +kernel) c875tll_closed c875tlr_closed
theorem c875trl_closed : every (GhostNGram.checkLocal c875M c875S 1) c875trl.values = true := by
  decide +kernel
theorem c875trr_closed : every (GhostNGram.checkLocal c875M c875S 1) c875trr.values = true := by
  decide +kernel
theorem c875tr_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c875trl c875trr (by decide +kernel) c875trl_closed c875trr_closed
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 1) c875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c875tl c875tr (by decide +kernel) c875tl_closed c875tr_closed
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 1032313267
noncomputable def c876tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc0f30fc03030f0c33003c00000c003c033c0
noncomputable def c876tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d0cf40c10f0403d0c073013f30001c004f01
noncomputable def c876tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c876tll c876tlr
noncomputable def c876trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f200380f2c3c83f2c0c833203f43fd00cb332
noncomputable def c876trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfcc0f3c3cccf3c3383ce0c3b30e033b3ce
noncomputable def c876tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c876trl c876trr
noncomputable def c876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c876tl c876tr
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c876t⟩
theorem c876tll_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tll.values = true := by
  decide +kernel
theorem c876tlr_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tlr.values = true := by
  decide +kernel
theorem c876tl_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c876tll c876tlr (by decide +kernel) c876tll_closed c876tlr_closed
theorem c876trl_closed : every (GhostNGram.checkLocal c876M c876S 1) c876trl.values = true := by
  decide +kernel
theorem c876trr_closed : every (GhostNGram.checkLocal c876M c876S 1) c876trr.values = true := by
  decide +kernel
theorem c876tr_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c876trl c876trr (by decide +kernel) c876trl_closed c876trr_closed
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 1) c876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c876tl c876tr (by decide +kernel) c876tl_closed c876tr_closed
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 1035513267
noncomputable def c877tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3330fc03030f0c33003c00000c003c033c0
noncomputable def c877tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dcc04f0100f7001cf30fcc0004301
noncomputable def c877tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c877tll c877tlr
noncomputable def c877trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3b0f20fcb3f20ccb332ccf4032c0c80f2
noncomputable def c877trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3cf380f3c3cf0ce0c3b30e03383ce
noncomputable def c877tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c877trl c877trr
noncomputable def c877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c877tl c877tr
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c877t⟩
theorem c877tll_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tll.values = true := by
  decide +kernel
theorem c877tlr_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tlr.values = true := by
  decide +kernel
theorem c877tl_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c877tll c877tlr (by decide +kernel) c877tll_closed c877tlr_closed
theorem c877trl_closed : every (GhostNGram.checkLocal c877M c877S 1) c877trl.values = true := by
  decide +kernel
theorem c877trr_closed : every (GhostNGram.checkLocal c877M c877S 1) c877trr.values = true := by
  decide +kernel
theorem c877tr_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c877trl c877trr (by decide +kernel) c877trl_closed c877trr_closed
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 1) c877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c877tl c877tr (by decide +kernel) c877tl_closed c877tr_closed
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 1045113267
noncomputable def c878tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30303c0cf00fc0cc00f000000c000c00cc0
noncomputable def c878tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c04c010c073013f3000133303cccf33001
noncomputable def c878tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c878tll c878tlr
noncomputable def c878trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb33203cb0f200cb032c0f433dccf4332
noncomputable def c878trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3cf380f3c3cf0cec03b30e03383ce
noncomputable def c878tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c878trl c878trr
noncomputable def c878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c878tl c878tr
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c878t⟩
theorem c878tll_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tll.values = true := by
  decide +kernel
theorem c878tlr_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tlr.values = true := by
  decide +kernel
theorem c878tl_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c878tll c878tlr (by decide +kernel) c878tll_closed c878tlr_closed
theorem c878trl_closed : every (GhostNGram.checkLocal c878M c878S 1) c878trl.values = true := by
  decide +kernel
theorem c878trr_closed : every (GhostNGram.checkLocal c878M c878S 1) c878trr.values = true := by
  decide +kernel
theorem c878tr_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c878trl c878trr (by decide +kernel) c878trl_closed c878trr_closed
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 1) c878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c878tl c878tr (by decide +kernel) c878tl_closed c878tr_closed
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 1048313267
noncomputable def c879tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3330fc03030f0c33003c00000c003c033c0
noncomputable def c879tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d0c073013c07001cf30fcc0004c01
noncomputable def c879tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c879tll c879tlr
noncomputable def c879trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2ccc80f2c3cb0320cf733d00c8332
noncomputable def c879trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3cf380f3c3cf0cec03b30e03383ce
noncomputable def c879tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c879trl c879trr
noncomputable def c879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c879tl c879tr
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c879t⟩
theorem c879tll_closed : every (GhostNGram.checkLocal c879M c879S 1) c879tll.values = true := by
  decide +kernel
theorem c879tlr_closed : every (GhostNGram.checkLocal c879M c879S 1) c879tlr.values = true := by
  decide +kernel
theorem c879tl_closed : every (GhostNGram.checkLocal c879M c879S 1) c879tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c879tll c879tlr (by decide +kernel) c879tll_closed c879tlr_closed
theorem c879trl_closed : every (GhostNGram.checkLocal c879M c879S 1) c879trl.values = true := by
  decide +kernel
theorem c879trr_closed : every (GhostNGram.checkLocal c879M c879S 1) c879trr.values = true := by
  decide +kernel
theorem c879tr_closed : every (GhostNGram.checkLocal c879M c879S 1) c879tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c879trl c879trr (by decide +kernel) c879trl_closed c879trr_closed
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 1) c879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c879tl c879tr (by decide +kernel) c879tl_closed c879tr_closed
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 1054713267
noncomputable def c880tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c300cccf00fc030330c03300f000000c0003003c0
noncomputable def c880tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f433dcc04f0100f4001c0073cc33303cc3f30301
noncomputable def c880tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c880tll c880tlr
noncomputable def c880trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3b30ecfc800ec0380f2c3c833200cb032ccc83f2
noncomputable def c880trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cccf3ccccf3303cf03330cf3cec3383ce00cc333
noncomputable def c880tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c880trl c880trr
noncomputable def c880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c880tl c880tr
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c880t⟩
theorem c880tll_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tll.values = true := by
  decide +kernel
theorem c880tlr_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tlr.values = true := by
  decide +kernel
theorem c880tl_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c880tll c880tlr (by decide +kernel) c880tll_closed c880tlr_closed
theorem c880trl_closed : every (GhostNGram.checkLocal c880M c880S 1) c880trl.values = true := by
  decide +kernel
theorem c880trr_closed : every (GhostNGram.checkLocal c880M c880S 1) c880trr.values = true := by
  decide +kernel
theorem c880tr_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c880trl c880trr (by decide +kernel) c880trl_closed c880trr_closed
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 1) c880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c880tl c880tr (by decide +kernel) c880tl_closed c880tr_closed
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 1061113267
noncomputable def c881tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0ccf00fc03030cc00000c003c003c0
noncomputable def c881tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d0c073013c040010f333cc3f33001
noncomputable def c881tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c881tll c881tlr
noncomputable def c881trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2ccc80f2c3cb0320cf733d00c8332
noncomputable def c881trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3cff80f3c3cf0fec0fb33e03f83fe
noncomputable def c881tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c881trl c881trr
noncomputable def c881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c881tl c881tr
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c881t⟩
theorem c881tll_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tll.values = true := by
  decide +kernel
theorem c881tlr_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tlr.values = true := by
  decide +kernel
theorem c881tl_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c881tll c881tlr (by decide +kernel) c881tll_closed c881tlr_closed
theorem c881trl_closed : every (GhostNGram.checkLocal c881M c881S 1) c881trl.values = true := by
  decide +kernel
theorem c881trr_closed : every (GhostNGram.checkLocal c881M c881S 1) c881trr.values = true := by
  decide +kernel
theorem c881tr_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c881trl c881trr (by decide +kernel) c881trl_closed c881trr_closed
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 1) c881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c881tl c881tr (by decide +kernel) c881tl_closed c881tr_closed
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 1070713267
noncomputable def c882tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x11688806929000795c4d24001e5700000002201011201468d089a000b93c000000004000448000100000028b4402529000795c
noncomputable def c882tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x145a4e52b8000383a4ae0000e0d347800058ba4a40002e793490000bae000800012280020a2d48a94a40002e7889a00027c6
noncomputable def c882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536881317) c882tl c882tr
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xa228b40010000), (unpackWindows 7 3 5 0x44d1349525294a402240020000), c882t⟩
theorem c882tl_closed : every (GhostNGram.checkLocal c882M c882S 2) c882tl.values = true := by
  decide +kernel
theorem c882tr_closed : every (GhostNGram.checkLocal c882M c882S 2) c882tr.values = true := by
  decide +kernel
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 2) c882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536881317) c882tl c882tr (by decide +kernel) c882tl_closed c882tr_closed
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 1077113267
noncomputable def c883tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0ccf00fc03030cc00000c003c003c0
noncomputable def c883tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d0c073013c040010f333cc3f33001
noncomputable def c883tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c883tll c883tlr
noncomputable def c883trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2ccc80f2c3cb0320cf733d00c8332
noncomputable def c883trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3cff80f3c3cf0fec0fb33e03f83fe
noncomputable def c883tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c883trl c883trr
noncomputable def c883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c883tl c883tr
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c883t⟩
theorem c883tll_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tll.values = true := by
  decide +kernel
theorem c883tlr_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tlr.values = true := by
  decide +kernel
theorem c883tl_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c883tll c883tlr (by decide +kernel) c883tll_closed c883tlr_closed
theorem c883trl_closed : every (GhostNGram.checkLocal c883M c883S 1) c883trl.values = true := by
  decide +kernel
theorem c883trr_closed : every (GhostNGram.checkLocal c883M c883S 1) c883trr.values = true := by
  decide +kernel
theorem c883tr_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c883trl c883trr (by decide +kernel) c883trl_closed c883trr_closed
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 1) c883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c883tl c883tr (by decide +kernel) c883tl_closed c883tr_closed
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 1080313267
noncomputable def c884tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3330fc03030f0c33003c00000c003c033c0
noncomputable def c884tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf04f0133043c1c004301cf30fcc0007301
noncomputable def c884tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c884tll c884tlr
noncomputable def c884trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c8332ccc80f2ccf403200f703d0cf7032
noncomputable def c884trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cf3fe03cf0f303fb0fecfcb03eccf83fe
noncomputable def c884tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c884trl c884trr
noncomputable def c884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c884tl c884tr
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c884t⟩
theorem c884tll_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tll.values = true := by
  decide +kernel
theorem c884tlr_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tlr.values = true := by
  decide +kernel
theorem c884tl_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c884tll c884tlr (by decide +kernel) c884tll_closed c884tlr_closed
theorem c884trl_closed : every (GhostNGram.checkLocal c884M c884S 1) c884trl.values = true := by
  decide +kernel
theorem c884trr_closed : every (GhostNGram.checkLocal c884M c884S 1) c884trr.values = true := by
  decide +kernel
theorem c884tr_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c884trl c884trr (by decide +kernel) c884trl_closed c884trr_closed
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 1) c884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c884tl c884tr (by decide +kernel) c884tl_closed c884tr_closed
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 1083513267
noncomputable def c885tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf00f40f01000f7f3cc0cf30f3cc00004f0ccfc03030cc00f0000000c00330003c033f0cc
noncomputable def c885tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f3003ccf0f3303f8c03ef00fbc0fe3cfc803f20cfc8f0f2f00c830f2fc3cbf3f2
noncomputable def c885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c885tl c885tr
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c885t⟩
theorem c885tl_closed : every (GhostNGram.checkLocal c885M c885S 2) c885tl.values = true := by
  decide +kernel
theorem c885tr_closed : every (GhostNGram.checkLocal c885M c885S 2) c885tr.values = true := by
  decide +kernel
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 2) c885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c885tl c885tr (by decide +kernel) c885tl_closed c885tr_closed
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 1086713267
noncomputable def c886tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3330fc03030f0c33003c00000c003c033c0
noncomputable def c886tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf4f0100f703dc004301cf30fcc0007301
noncomputable def c886tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c886tll c886tlr
noncomputable def c886trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf83f2cfcb03eccc80f200cb0320ccb0f2
noncomputable def c886trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff333cc3f3cfcc0f3c3f83fecffb0f3
noncomputable def c886tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c886trl c886trr
noncomputable def c886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c886tl c886tr
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c886t⟩
theorem c886tll_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tll.values = true := by
  decide +kernel
theorem c886tlr_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tlr.values = true := by
  decide +kernel
theorem c886tl_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c886tll c886tlr (by decide +kernel) c886tll_closed c886tlr_closed
theorem c886trl_closed : every (GhostNGram.checkLocal c886M c886S 1) c886trl.values = true := by
  decide +kernel
theorem c886trr_closed : every (GhostNGram.checkLocal c886M c886S 1) c886trr.values = true := by
  decide +kernel
theorem c886tr_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c886trl c886trr (by decide +kernel) c886trl_closed c886trr_closed
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 1) c886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c886tl c886tr (by decide +kernel) c886tl_closed c886tr_closed
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 3585913287
noncomputable def c887tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5d200001026904000299d62e829bed000000002201000137888040458053a3c5b16014e8f00458000100000000004020838000100000029bc4008ba0a6fb40
noncomputable def c887tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x8ba000284f62e8000a13d8b60a6f5da0000014de4d74800537a3000800016280020a6f58a011737d99456c5cdf6651a4100000e088b60a6f5da
noncomputable def c887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536881581) c887tl c887tr
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xa629bc0010000), (unpackWindows 10 3 5 0x18ba11745d20c5b08b62d8b011748200020000), c887t⟩
theorem c887tl_closed : every (GhostNGram.checkLocal c887M c887S 2) c887tl.values = true := by
  decide +kernel
theorem c887tr_closed : every (GhostNGram.checkLocal c887M c887S 2) c887tr.values = true := by
  decide +kernel
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 2) c887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536881581) c887tl c887tr (by decide +kernel) c887tl_closed c887tr_closed
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 4865913287
noncomputable def c888tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x10e27cd100043804f82c010f343e0b000009eb100000000004000438000100830e000040000021eb100
noncomputable def c888tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3c180009e740003d6220100080009e760c3cd0f84c010e87cd1020c3a1f3440830e013e1300000002201
noncomputable def c888tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2251512820800) c888tll c888tlr
noncomputable def c888trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x13d64cf0609f33a23c1887cce8800209eb38a3c18f9a1e74002000038a3c180000e2800221eb38a
noncomputable def c888trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x61e0f9a18fd878000263f21e0f9a18fd8784d0f9b321e0013e6cd878004f9b321e1343e6cc878000263f
noncomputable def c888tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 80803219) c888trl c888trr
noncomputable def c888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 602310557) c888tl c888tr
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x21f313e7343c027a1eb13d6f9a00010000), (unpackWindows 7 3 5 0xc3c08781e0c830e021c0020000), c888t⟩
theorem c888tll_closed : every (GhostNGram.checkLocal c888M c888S 2) c888tll.values = true := by
  decide +kernel
theorem c888tlr_closed : every (GhostNGram.checkLocal c888M c888S 2) c888tlr.values = true := by
  decide +kernel
theorem c888tl_closed : every (GhostNGram.checkLocal c888M c888S 2) c888tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2251512820800) c888tll c888tlr (by decide +kernel) c888tll_closed c888tlr_closed
theorem c888trl_closed : every (GhostNGram.checkLocal c888M c888S 2) c888trl.values = true := by
  decide +kernel
theorem c888trr_closed : every (GhostNGram.checkLocal c888M c888S 2) c888trr.values = true := by
  decide +kernel
theorem c888tr_closed : every (GhostNGram.checkLocal c888M c888S 2) c888tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 80803219) c888trl c888trr (by decide +kernel) c888trl_closed c888trr_closed
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 2) c888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 602310557) c888tl c888tr (by decide +kernel) c888tl_closed c888tr_closed
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 11265913287
noncomputable def c889tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc03303cc00f00f000000c00f003f00
noncomputable def c889tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f430100f4fcc3030f0c3330001
noncomputable def c889tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16320) c889tll c889tlr
noncomputable def c889trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc0f20fc83323cf403230c8f32
noncomputable def c889trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3c0cfc33f00f03cf0f3cfcf30f
noncomputable def c889tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c889trl c889trr
noncomputable def c889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c889tl c889tr
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c889t⟩
theorem c889tll_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tll.values = true := by
  decide +kernel
theorem c889tlr_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tlr.values = true := by
  decide +kernel
theorem c889tl_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16320) c889tll c889tlr (by decide +kernel) c889tll_closed c889tlr_closed
theorem c889trl_closed : every (GhostNGram.checkLocal c889M c889S 1) c889trl.values = true := by
  decide +kernel
theorem c889trr_closed : every (GhostNGram.checkLocal c889M c889S 1) c889trr.values = true := by
  decide +kernel
theorem c889tr_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c889trl c889trr (by decide +kernel) c889trl_closed c889trr_closed
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 1) c889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c889tl c889tr (by decide +kernel) c889tl_closed c889tr_closed
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 16385913287
noncomputable def c890tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2914000299d0008000a6b40000002201000136888057488000409000029b44000458053a34000000004022838000100011600004008ba0a6dc44
noncomputable def c890tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5d30013f7bd74c0053bb722e8000a33d74c004fddf000829b56280000053693a62e0009f3691400003820008000162974880536a3
noncomputable def c890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2855482173373) c890tl c890tr
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xa629b40010000), (unpackWindows 7 3 5 0xba608ba2e91011748a00020000), c890t⟩
theorem c890tl_closed : every (GhostNGram.checkLocal c890M c890S 2) c890tl.values = true := by
  decide +kernel
theorem c890tr_closed : every (GhostNGram.checkLocal c890M c890S 2) c890tr.values = true := by
  decide +kernel
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 2) c890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2855482173373) c890tl c890tr (by decide +kernel) c890tl_closed c890tr_closed
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 24065913287
noncomputable def c891tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3ad97e640022b65f990117816ce5401deb5b3950117ad6ce540112015f5308978002e5400000000400044800010000002bcc400077816ce54
noncomputable def c891tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x22b5b2ef40020002ba5011205b2ef4003ad6cbbd045eb5ad9c0000000220101de05ad9c0117816b67001deb5ad9c00005e62201
noncomputable def c891tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590423832176) c891tll c891tlr
noncomputable def c891trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22d97ca73bf8002d6cd2fe000058b0000015e64c0002d97c9f01120155fa8003ad957f2000800012280020af348a0000cbe6248008ad957f2
noncomputable def c891trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x478b5b2b7c07e016cadf047805b2b7c07e2d6cadf8bf8b5ad6cc0002d97cc73bf805ad6ce2fe016b5b33bf8b5ad6cc89d0002adf
noncomputable def c891tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2404644861363) c891trl c891trr
noncomputable def c891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 53449602) c891tl c891tr
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x16cb805715e6b5b00b62d6b02d6002c0010000), (unpackWindows 8 3 5 0x2208bc89780ef0112001c0020000), c891t⟩
theorem c891tll_closed : every (GhostNGram.checkLocal c891M c891S 2) c891tll.values = true := by
  decide +kernel
theorem c891tlr_closed : every (GhostNGram.checkLocal c891M c891S 2) c891tlr.values = true := by
  decide +kernel
theorem c891tl_closed : every (GhostNGram.checkLocal c891M c891S 2) c891tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590423832176) c891tll c891tlr (by decide +kernel) c891tll_closed c891tlr_closed
theorem c891trl_closed : every (GhostNGram.checkLocal c891M c891S 2) c891trl.values = true := by
  decide +kernel
theorem c891trr_closed : every (GhostNGram.checkLocal c891M c891S 2) c891trr.values = true := by
  decide +kernel
theorem c891tr_closed : every (GhostNGram.checkLocal c891M c891S 2) c891tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2404644861363) c891trl c891trr (by decide +kernel) c891trl_closed c891trr_closed
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 2) c891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 53449602) c891tl c891tr (by decide +kernel) c891tl_closed c891tr_closed
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part011
