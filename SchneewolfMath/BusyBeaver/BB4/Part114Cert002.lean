import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part114
noncomputable def c242M : Machine 4 := unpackMachine4 21784305497
noncomputable def c242t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ce3c0fc03f20c3f40032000380f010030430fc000c030300000400fd
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c242t⟩
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 2) c242t.values = true := by
  decide +kernel
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 88313237
noncomputable def c243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0fd00c800e033000100c0c3000300c1
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c243t⟩
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  decide +kernel
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 88313257
noncomputable def c244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c3c303f40320038001030400c00c0c30033003d
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c244t⟩
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  decide +kernel
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 88313277
noncomputable def c245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303f4032003800100c0c3003300c1
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c245t⟩
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  decide +kernel
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 216313237
noncomputable def c246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c13304f010c073010304001c004c3000c30303030c01
noncomputable def c246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf0cfc3033b0ce0f0f0f2003b032c3f403203cb00e
noncomputable def c246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c246tl c246tr
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c246t⟩
theorem c246tl_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tl.values = true := by
  decide +kernel
theorem c246tr_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tr.values = true := by
  decide +kernel
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c246tl c246tr (by decide +kernel) c246tl_closed c246tr_closed
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 216313257
noncomputable def c247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3073013c040c1000700100c0c303030301
noncomputable def c247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0f0ce0f0f3c3c3c800ec3f403203c80ce
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c247t⟩
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tl.values = true := by
  decide +kernel
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tr.values = true := by
  decide +kernel
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 216313277
noncomputable def c248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c103f73013c040c1000700100c0c303030301
noncomputable def c248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0f0ce0f0f3c3c3c800e00cb03203c80ce
noncomputable def c248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c248tl c248tr
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c248t⟩
theorem c248tl_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tl.values = true := by
  decide +kernel
theorem c248tr_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tr.values = true := by
  decide +kernel
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c248tl c248tr (by decide +kernel) c248tl_closed c248tr_closed
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 216313297
noncomputable def c249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c103f73013c040c1000700100c0c303030301
noncomputable def c249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0f0030f0f3c300380ce00c80f2c3cb0ce
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c249t⟩
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tl.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tr.values = true := by
  decide +kernel
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 216313457
noncomputable def c250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3070c1cc04f01fc07001f004c3c00c0c300004301
noncomputable def c250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0ffc3c3383c3cf0f0f2003b032c3f403203c80ce
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c250t⟩
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tl.values = true := by
  decide +kernel
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tr.values = true := by
  decide +kernel
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 216313497
noncomputable def c251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3040fd3c07f0103070010c04c3c00c0c300007301
noncomputable def c251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0ffc3f00c3c3cf0c00e03380f200cb032c3cb0ce
noncomputable def c251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c251tl c251tr
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c251t⟩
theorem c251tl_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tl.values = true := by
  decide +kernel
theorem c251tr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tr.values = true := by
  decide +kernel
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c251tl c251tr (by decide +kernel) c251tl_closed c251tr_closed
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 2840313217
noncomputable def c252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf00380c30f0c03d03f400100c0c300304032
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c252t⟩
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  decide +kernel
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 4120313217
noncomputable def c253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00c800e0f0c0c100c0c3000040fd
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c253t⟩
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  decide +kernel
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 7960313217
noncomputable def c254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304ff00004f3000c0c300cc0cf0
noncomputable def c254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3c3033c00e0ff40320cc830e
noncomputable def c254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c254tl c254tr
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c254t⟩
theorem c254tl_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tl.values = true := by
  decide +kernel
theorem c254tr_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tr.values = true := by
  decide +kernel
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c254tl c254tr (by decide +kernel) c254tl_closed c254tr_closed
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 15640313217
noncomputable def c255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc03200383c30304c3d00c0c3000040fd
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c255t⟩
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  decide +kernel
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 408313217
noncomputable def c256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3003830e00c80fd0ff43320004cf03fc033000c0c303cc00c1
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c256t⟩
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  decide +kernel
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 472313237
noncomputable def c257tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3300c3030ff00fc33f000330f03cc00f00cc0030c0c0c30ccc0cf0
noncomputable def c257tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c13c040c10c0700130073013f303cccf330cc3c300cc3330001
noncomputable def c257tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c257tll c257tlr
noncomputable def c257trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f2ccc80f2c0cb3fd00c8332c3f733d03f4fc10f073c10cf43fd
noncomputable def c257trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c3c30f3ce030ccc3c33b30e033b00ecfc800e0c383ce
noncomputable def c257tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c257trl c257trr
noncomputable def c257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c257tl c257tr
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c257t⟩
theorem c257tll_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tll.values = true := by
  decide +kernel
theorem c257tlr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tlr.values = true := by
  decide +kernel
theorem c257tl_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c257tll c257tlr (by decide +kernel) c257tll_closed c257tlr_closed
theorem c257trl_closed : every (GhostNGram.checkLocal c257M c257S 1) c257trl.values = true := by
  decide +kernel
theorem c257trr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257trr.values = true := by
  decide +kernel
theorem c257tr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c257trl c257trr (by decide +kernel) c257trl_closed c257trr_closed
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c257tl c257tr (by decide +kernel) c257tl_closed c257tr_closed
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 472313257
noncomputable def c258tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c258tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333dcf0703d0cf40c10c073013c070c1
noncomputable def c258tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c258tll c258tlr
noncomputable def c258trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f203cb0f20fc8032c3f43fdcff4332
noncomputable def c258trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3330c3c3cf0c0c30c380ce0f3b0c3
noncomputable def c258tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c258trl c258trr
noncomputable def c258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c258tl c258tr
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c258t⟩
theorem c258tll_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tll.values = true := by
  decide +kernel
theorem c258tlr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tlr.values = true := by
  decide +kernel
theorem c258tl_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c258tll c258tlr (by decide +kernel) c258tll_closed c258tlr_closed
theorem c258trl_closed : every (GhostNGram.checkLocal c258M c258S 1) c258trl.values = true := by
  decide +kernel
theorem c258trr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258trr.values = true := by
  decide +kernel
theorem c258tr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c258trl c258trr (by decide +kernel) c258trl_closed c258trr_closed
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c258tl c258tr (by decide +kernel) c258tl_closed c258tr_closed
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 472313277
noncomputable def c259tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c259tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f433dccf40fd3c040c13004301cc070c1
noncomputable def c259tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c259tll c259tlr
noncomputable def c259trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3b0f20fcb3f20ccb332cff4032c0c80f2
noncomputable def c259trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0ccc30f0f3c3cf380c30c3b30ec33b0c3
noncomputable def c259tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c259trl c259trr
noncomputable def c259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c259tl c259tr
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c259t⟩
theorem c259tll_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tll.values = true := by
  decide +kernel
theorem c259tlr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tlr.values = true := by
  decide +kernel
theorem c259tl_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c259tll c259tlr (by decide +kernel) c259tll_closed c259tlr_closed
theorem c259trl_closed : every (GhostNGram.checkLocal c259M c259S 1) c259trl.values = true := by
  decide +kernel
theorem c259trr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259trr.values = true := by
  decide +kernel
theorem c259tr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c259trl c259trr (by decide +kernel) c259trl_closed c259trr_closed
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c259tl c259tr (by decide +kernel) c259tl_closed c259tr_closed
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 728313237
noncomputable def c260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304001c004ccc00c0c30c033ccc
noncomputable def c260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcc00e03f70fd00c83f3
noncomputable def c260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c260tl c260tr
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c260t⟩
theorem c260tl_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tl.values = true := by
  decide +kernel
theorem c260tr_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tr.values = true := by
  decide +kernel
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c260tl c260tr (by decide +kernel) c260tl_closed c260tr_closed
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 728313257
noncomputable def c261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f700103070c13333ccc00c0c30f030001
noncomputable def c261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf3c3f4032003bcf3
noncomputable def c261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c261tl c261tr
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c261t⟩
theorem c261tl_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tl.values = true := by
  decide +kernel
theorem c261tr_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tr.values = true := by
  decide +kernel
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c261tl c261tr (by decide +kernel) c261tl_closed c261tr_closed
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 728313277
noncomputable def c262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc304c01f0040c1f33000100c0c303333001
noncomputable def c262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcc00ec3f4032c0cb00e
noncomputable def c262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c262tl c262tr
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c262t⟩
theorem c262tl_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tl.values = true := by
  decide +kernel
theorem c262tr_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tr.values = true := by
  decide +kernel
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c262tl c262tr (by decide +kernel) c262tl_closed c262tr_closed
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 5912313217
noncomputable def c263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f403203f70fd33f4c01030400100c0c30c0070c1
noncomputable def c263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cf3f3c0cfc33c3cfcfccff300380330fcc00f
noncomputable def c263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c263tl c263tr
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c263t⟩
theorem c263tl_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tl.values = true := by
  decide +kernel
theorem c263tr_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tr.values = true := by
  decide +kernel
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c263tl c263tr (by decide +kernel) c263tl_closed c263tr_closed
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 8472313217
noncomputable def c264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd3fc00010304f3000c0c300cc0cf0
noncomputable def c264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c30e0fcc3320ff4ffd00c800e
noncomputable def c264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c264tl c264tr
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c264t⟩
theorem c264tl_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tl.values = true := by
  decide +kernel
theorem c264tr_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tr.values = true := by
  decide +kernel
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c264tl c264tr (by decide +kernel) c264tl_closed c264tr_closed
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 18712313217
noncomputable def c265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c8cfd03f70fdf3f7c01030400100c0c30c0070c1
noncomputable def c265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcfffff3f0ff3f3f0cc3f33fcccff
noncomputable def c265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c265tl c265tr
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c265t⟩
theorem c265tl_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tl.values = true := by
  decide +kernel
theorem c265tr_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tr.values = true := by
  decide +kernel
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c265tl c265tr (by decide +kernel) c265tl_closed c265tr_closed
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 3480313217
noncomputable def c266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb03d03f70fdc0040c100c0c3000070c1
noncomputable def c266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfffcfc0f333f3f333cfcf30fccff3
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c266t⟩
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tl.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tr.values = true := by
  decide +kernel
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 4760313217
noncomputable def c267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40c1c3040fdc004c0100c0c300007c01
noncomputable def c267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf3fcfff3333c3f3c0c800ec03b3f3
noncomputable def c267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c267tl c267tr
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c267t⟩
theorem c267tl_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tl.values = true := by
  decide +kernel
theorem c267tr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tr.values = true := by
  decide +kernel
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c267tl c267tr (by decide +kernel) c267tl_closed c267tr_closed
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 11160313217
noncomputable def c268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3f3333c00e00c83320c380fd00040c133c003030c0f303fc03fd
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c268t⟩
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  decide +kernel
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 16280313217
noncomputable def c269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc03200383f30307c3d00c0c3000040fd
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c269t⟩
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  decide +kernel
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 17560313217
noncomputable def c270tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfffc00001ff3c3ff30fc3c3f3f0fccc3fc300ccc3f030000c030300f0c03f30
noncomputable def c270tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfffd000c8fcfd3c3f40cfd3cff4333d0fcf40c3d000f4303d0f0f400fd
noncomputable def c270tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c270tll c270tlr
noncomputable def c270trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc38ff0e0cc383c0e3f038f30e3c038000e0c038f332030c8fc323fcc80c0e
noncomputable def c270trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff0fffc0cff003fc30ff0f3fc03f30c0fcffce3f338f3ce003cc3c3f
noncomputable def c270tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c270trl c270trr
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c270t⟩
theorem c270tll_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tll.values = true := by
  decide +kernel
theorem c270tlr_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tlr.values = true := by
  decide +kernel
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c270tll c270tlr (by decide +kernel) c270tll_closed c270tlr_closed
theorem c270trl_closed : every (GhostNGram.checkLocal c270M c270S 2) c270trl.values = true := by
  decide +kernel
theorem c270trr_closed : every (GhostNGram.checkLocal c270M c270S 2) c270trr.values = true := by
  decide +kernel
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c270trl c270trr (by decide +kernel) c270trl_closed c270trr_closed
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 2) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 1048313237
noncomputable def c271tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc33000cc030c0c0fc33f000c303030c0ff0
noncomputable def c271tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c304301cc04f0100070010f333cc3f30c01
noncomputable def c271tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c271tll c271tlr
noncomputable def c271trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3cb3fd00cb03203f70fd0f073c13f043fd
noncomputable def c271trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcf3ce0fcf3f3033b0cecfc800ec0383ce
noncomputable def c271tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c271trl c271trr
noncomputable def c271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c271tl c271tr
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c271t⟩
theorem c271tll_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tll.values = true := by
  decide +kernel
theorem c271tlr_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tlr.values = true := by
  decide +kernel
theorem c271tl_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c271tll c271tlr (by decide +kernel) c271tll_closed c271tlr_closed
theorem c271trl_closed : every (GhostNGram.checkLocal c271M c271S 1) c271trl.values = true := by
  decide +kernel
theorem c271trr_closed : every (GhostNGram.checkLocal c271M c271S 1) c271trr.values = true := by
  decide +kernel
theorem c271tr_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c271trl c271trr (by decide +kernel) c271trl_closed c271trr_closed
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c271tl c271tr (by decide +kernel) c271tl_closed c271tr_closed
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 1048313257
noncomputable def c272tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cc3030ccc0f333f000c0c300fc0ff0
noncomputable def c272tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f0730100070010c04f01
noncomputable def c272tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c272tll c272tlr
noncomputable def c272trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f200c80f2c3c83fdc0f40fdc3f73fd
noncomputable def c272trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff333cc3f3cfcc3ce00380cec33b3ce
noncomputable def c272tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c272trl c272trr
noncomputable def c272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c272tl c272tr
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c272t⟩
theorem c272tll_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tll.values = true := by
  decide +kernel
theorem c272tlr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tlr.values = true := by
  decide +kernel
theorem c272tl_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c272tll c272tlr (by decide +kernel) c272tll_closed c272tlr_closed
theorem c272trl_closed : every (GhostNGram.checkLocal c272M c272S 1) c272trl.values = true := by
  decide +kernel
theorem c272trr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272trr.values = true := by
  decide +kernel
theorem c272tr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c272trl c272trr (by decide +kernel) c272trl_closed c272trr_closed
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c272tl c272tr (by decide +kernel) c272tl_closed c272tr_closed
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 1048313277
noncomputable def c273tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f30ccc0f333cccfc0ff000c0c300fc0c0c
noncomputable def c273tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f07301c004c010c04f01
noncomputable def c273tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c273tll c273tlr
noncomputable def c273trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c0c80f2c3cb3fd03f70fd0ff4032
noncomputable def c273trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cf383f3cfcf0ce003b00e03383ce
noncomputable def c273tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c273trl c273trr
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c273t⟩
theorem c273tll_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tll.values = true := by
  decide +kernel
theorem c273tlr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tlr.values = true := by
  decide +kernel
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c273tll c273tlr (by decide +kernel) c273tll_closed c273tlr_closed
theorem c273trl_closed : every (GhostNGram.checkLocal c273M c273S 1) c273trl.values = true := by
  decide +kernel
theorem c273trr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273trr.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c273trl c273trr (by decide +kernel) c273trl_closed c273trr_closed
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 1112313237
noncomputable def c274tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf300ccc330ccc003300c00c303030c0c0c
noncomputable def c274tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3304f0103070c130043013f30001c007301
noncomputable def c274tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c274tll c274tlr
noncomputable def c274trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c8032c0c80f2c3f43fdcf04fc103f73fd
noncomputable def c274trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcf3ce0fcf3f3033b0cecfc800ec0383ce
noncomputable def c274tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c274trl c274trr
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c274t⟩
theorem c274tll_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tll.values = true := by
  decide +kernel
theorem c274tlr_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tlr.values = true := by
  decide +kernel
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c274tll c274tlr (by decide +kernel) c274tll_closed c274tlr_closed
theorem c274trl_closed : every (GhostNGram.checkLocal c274M c274S 1) c274trl.values = true := by
  decide +kernel
theorem c274trr_closed : every (GhostNGram.checkLocal c274M c274S 1) c274trr.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c274trl c274trr (by decide +kernel) c274trl_closed c274trr_closed
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 1112313257
noncomputable def c275tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc04001c004ccc00c0c303030fcc
noncomputable def c275tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4fc1c0f43c13c040c1c3073c1
noncomputable def c275tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c275tll c275tlr
noncomputable def c275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfcf3cec3383ce33cc00e0fcb3f203c83fdcff4032c3c80ce
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c275t⟩
theorem c275tll_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tll.values = true := by
  decide +kernel
theorem c275tlr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tlr.values = true := by
  decide +kernel
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c275tll c275tlr (by decide +kernel) c275tll_closed c275tlr_closed
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tr.values = true := by
  decide +kernel
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 1112313277
noncomputable def c276tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3004001c004ccc00c0c303030fcc
noncomputable def c276tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f73c13f070c1cc04f0103043c1
noncomputable def c276tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c276tll c276tlr
noncomputable def c276trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcb0f20fcb0320ff73fd00c80f2
noncomputable def c276trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcc3cec0380cec33b3ce
noncomputable def c276tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c276trl c276trr
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c276t⟩
theorem c276tll_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tll.values = true := by
  decide +kernel
theorem c276tlr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tlr.values = true := by
  decide +kernel
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c276tll c276tlr (by decide +kernel) c276tll_closed c276tlr_closed
theorem c276trl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276trl.values = true := by
  decide +kernel
theorem c276trr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276trr.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c276trl c276trr (by decide +kernel) c276trl_closed c276trr_closed
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 1176313237
noncomputable def c277tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc030400fdc0007f3cc0000400c1ccf33c0cc0cf33000c000c0303030330f3cc
noncomputable def c277tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fcfc3f300fcffff20003b03f3cffcbcff20ffcb0ff2000c80ff233fc8fff2
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c277t⟩
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tl.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tr.values = true := by
  decide +kernel
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 2) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 1176313257
noncomputable def c278tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfd303f40f0100304c03d0cf303fcc000c030300c3300001
noncomputable def c278tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f30ffcc0fce0c3cc03f303fc8000e33ff4003200fc803ce
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c278t⟩
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tl.values = true := by
  decide +kernel
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tr.values = true := by
  decide +kernel
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 2) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 1176313277
noncomputable def c279tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcccc33033ccccf33300c000c03030cc0c030cc
noncomputable def c279tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc040f010fc043301000043001cc0073301
noncomputable def c279tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212940) c279tll c279tlr
noncomputable def c279trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff200fc8c3f203fc8c032003f4c0fd000c8c0f2
noncomputable def c279trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfcc03f30cfcc0fce30038c0ce30f38cfce
noncomputable def c279tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c279trl c279trr
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c279t⟩
theorem c279tll_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tll.values = true := by
  decide +kernel
theorem c279tlr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tlr.values = true := by
  decide +kernel
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212940) c279tll c279tlr (by decide +kernel) c279tll_closed c279tlr_closed
theorem c279trl_closed : every (GhostNGram.checkLocal c279M c279S 2) c279trl.values = true := by
  decide +kernel
theorem c279trr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279trr.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c279trl c279trr (by decide +kernel) c279trl_closed c279trr_closed
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 2) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 408689437
noncomputable def c280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30403c0cf00013cc0cf000c0c300cc0ff0
noncomputable def c280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3300cf03330c00e0f340320cc830e
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c280t⟩
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tl.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tr.values = true := by
  decide +kernel
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 408713437
noncomputable def c281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33433c00040c133c0ff000c0c303cc003c
noncomputable def c281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc30c0cf03330c30e00c83320038c03
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c281t⟩
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tl.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tr.values = true := by
  decide +kernel
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 408793437
noncomputable def c282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30403c0cf00013cc0cf000c0c300cc0ff0
noncomputable def c282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0cf03330c3c3003830e0ff40320cc8c03
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c282t⟩
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tl.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tr.values = true := by
  decide +kernel
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 2968641537
noncomputable def c283tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0307330100304c30100c0703010cc070001c00f00001303c00030003c300f0000f0c001
noncomputable def c283tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc03c30030c03f00ce0003800ce3033b00f2c00c800f2ccf0703c130f0433c1000c8c0f2
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c283t⟩
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tl.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tr.values = true := by
  decide +kernel
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 2) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 18328641537
noncomputable def c284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc100043013ff3cfc0ff3ffc03f0c3cf0f03f000c00f000f0cfc
noncomputable def c284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fcc3ff0ffcff300c0ce0f383f200c80f2003bc03
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c284t⟩
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tl.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tr.values = true := by
  decide +kernel
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 1688641577
noncomputable def c285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c13304c01f0040c1c0f000100c303000f3001
noncomputable def c285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c00ec038c03c3c8cf200cb03203cbcf2
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c285t⟩
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tl.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tr.values = true := by
  decide +kernel
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 2968641577
noncomputable def c286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cc03303fcf2c3c8cf2003803203070c1000403000f303cc0040f2
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c286t⟩
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  decide +kernel
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 4248641577
noncomputable def c287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80c1c30400100c003cc0f3001
noncomputable def c287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc03303fcf203cb0f233c800e
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c287t⟩
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tl.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tr.values = true := by
  decide +kernel
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 15768641577
noncomputable def c288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32f0040c1c30400100c003cc0f3001
noncomputable def c288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcc0330ffcf203cb0f233c800e
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c288t⟩
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tl.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tr.values = true := by
  decide +kernel
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 18328641577
noncomputable def c289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0330fc0ce03c800e300c3010304c3c00c003c0004032
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c289t⟩
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  decide +kernel
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 408641597
noncomputable def c290t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccc3300c00e0c38f0300c8001030403c00c03300cf0332
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c290t⟩
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  decide +kernel
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 3032769217
noncomputable def c291tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3001cfc0ff00004cf000c00f0c3c03f0
noncomputable def c291tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf73c13f070c1cc04f0103043c1
noncomputable def c291tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c291tll c291tlr
noncomputable def c291trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcb0f20fc8032c3f43fdcff40f2
noncomputable def c291trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cc0f333f3ce033b0ce0f38c03
noncomputable def c291tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c291trl c291trr
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c291t⟩
theorem c291tll_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tll.values = true := by
  decide +kernel
theorem c291tlr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tlr.values = true := by
  decide +kernel
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c291tll c291tlr (by decide +kernel) c291tll_closed c291tlr_closed
theorem c291trl_closed : every (GhostNGram.checkLocal c291M c291S 1) c291trl.values = true := by
  decide +kernel
theorem c291trr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291trr.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c291trl c291trr (by decide +kernel) c291trl_closed c291trr_closed
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 4312769217
noncomputable def c292tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3001cfc0ff00004cf000c00f0c3c03f0
noncomputable def c292tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d0f073c13f040c10c073013c070c1
noncomputable def c292tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c292tll c292tlr
noncomputable def c292trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xec3c83f2cfcb0320ff73fd00c80f2
noncomputable def c292trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cc0f333f3ce033b0ce0f38c03
noncomputable def c292tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c292trl c292trr
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c292t⟩
theorem c292tll_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tll.values = true := by
  decide +kernel
theorem c292tlr_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tlr.values = true := by
  decide +kernel
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c292tll c292tlr (by decide +kernel) c292tll_closed c292tlr_closed
theorem c292trl_closed : every (GhostNGram.checkLocal c292M c292S 1) c292trl.values = true := by
  decide +kernel
theorem c292trr_closed : every (GhostNGram.checkLocal c292M c292S 1) c292trr.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c292trl c292trr (by decide +kernel) c292trl_closed c292trr_closed
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 5592769217
noncomputable def c293tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc010c04ff0000700133c03f000c00f0c3c33f0
noncomputable def c293tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff403dc0f43fd0f073c13c040c1c304fc1
noncomputable def c293tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c293tll c293tlr
noncomputable def c293trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ce000c0cec3383ce0fcb3f2c0c80f2c3c800e
noncomputable def c293trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cccf0f3f3cf303c0cf300c00fc03f0cf
noncomputable def c293tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c293trl c293trr
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c293t⟩
theorem c293tll_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tll.values = true := by
  decide +kernel
theorem c293tlr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tlr.values = true := by
  decide +kernel
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c293tll c293tlr (by decide +kernel) c293tll_closed c293tlr_closed
theorem c293trl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293trl.values = true := by
  decide +kernel
theorem c293trr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293trr.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c293trl c293trr (by decide +kernel) c293trl_closed c293trr_closed
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 1752785217
noncomputable def c294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc100f40c1c304cc1c004c0100c30300007c01
noncomputable def c294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c00ec038c03c3c8cf200cb03203cbcf2
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c294t⟩
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tl.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tr.values = true := by
  decide +kernel
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 1752793217
noncomputable def c295tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3301c004c010c070f000c3030ccc0001
noncomputable def c295tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf703d0cf4fc103070c1330403d
noncomputable def c295tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c295tll c295tlr
noncomputable def c295trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3800ec0380f2c0c8332cccb0f2
noncomputable def c295trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3ccc3303c0c3c338c033c0f0c3
noncomputable def c295tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c295trl c295trr
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c295t⟩
theorem c295tll_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tll.values = true := by
  decide +kernel
theorem c295tlr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tlr.values = true := by
  decide +kernel
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c295tll c295tlr (by decide +kernel) c295tll_closed c295tlr_closed
theorem c295trl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295trl.values = true := by
  decide +kernel
theorem c295trr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295trr.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c295trl c295trr (by decide +kernel) c295trl_closed c295trr_closed
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 14680689217
noncomputable def c296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3400103040cd3cc0cf000c0c300cc0ff0
noncomputable def c296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f330cfc300fcc030cc800e0c38f03
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c296t⟩
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tl.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tr.values = true := by
  decide +kernel
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 728689257
noncomputable def c297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc333334032003800100c3c300c300c1
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c297t⟩
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  decide +kernel
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 728689297
noncomputable def c298tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333030cc3c3300ccc00330000c330303c0c30330
noncomputable def c298tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc30c30cf0c30030c0c033300c3c033030c
noncomputable def c298tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62256) c298tlll c298tllr
noncomputable def c298tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf004cc01f30040c013cc300001c00070c01
noncomputable def c298tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf304ccc1f33040cc13f00400c1c03070cc1
noncomputable def c298tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211969) c298tlrl c298tlrr
noncomputable def c298tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c298tll c298tlr
noncomputable def c298trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cccd033370ccd3333430cd3f304c0cdf033730cd
noncomputable def c298trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3bc3320003b0332cf334003200cc8c332
noncomputable def c298trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c298trll c298trlr
noncomputable def c298trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303cc00f3c03cfc03330c3bc30e300cc3033
noncomputable def c298trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3cfccf30f3cf0cf30c3cf30f3033ccccf3
noncomputable def c298trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246003) c298trrl c298trrr
noncomputable def c298tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197390) c298trl c298trr
noncomputable def c298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212161) c298tl c298tr
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0xfcc3f0cc00), c298t⟩
theorem c298tlll_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tlll.values = true := by
  decide +kernel
theorem c298tllr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tllr.values = true := by
  decide +kernel
theorem c298tll_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62256) c298tlll c298tllr (by decide +kernel) c298tlll_closed c298tllr_closed
theorem c298tlrl_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tlrl.values = true := by
  decide +kernel
theorem c298tlrr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tlrr.values = true := by
  decide +kernel
theorem c298tlr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211969) c298tlrl c298tlrr (by decide +kernel) c298tlrl_closed c298tlrr_closed
theorem c298tl_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c298tll c298tlr (by decide +kernel) c298tll_closed c298tlr_closed
theorem c298trll_closed : every (GhostNGram.checkLocal c298M c298S 2) c298trll.values = true := by
  decide +kernel
theorem c298trlr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298trlr.values = true := by
  decide +kernel
theorem c298trl_closed : every (GhostNGram.checkLocal c298M c298S 2) c298trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c298trll c298trlr (by decide +kernel) c298trll_closed c298trlr_closed
theorem c298trrl_closed : every (GhostNGram.checkLocal c298M c298S 2) c298trrl.values = true := by
  decide +kernel
theorem c298trrr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298trrr.values = true := by
  decide +kernel
theorem c298trr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246003) c298trrl c298trrr (by decide +kernel) c298trrl_closed c298trrr_closed
theorem c298tr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197390) c298trl c298trr (by decide +kernel) c298trl_closed c298trr_closed
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 2) c298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212161) c298tl c298tr (by decide +kernel) c298tl_closed c298tr_closed
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 728689337
noncomputable def c299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33cccf03030c3c33ff00033f3000c3c30f3c0c0c
noncomputable def c299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30c38c333ccc0320cc8ccd00040c13f3400e
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c299t⟩
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tl.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tr.values = true := by
  decide +kernel
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 728689357
noncomputable def c300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff300010c33f0cf333ff00033f3000c3c30f3c3c0c
noncomputable def c300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30c38c333ccc0320cc8ccd3034f0d3f3400e
noncomputable def c300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c300tl c300tr
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c300t⟩
theorem c300tl_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tl.values = true := by
  decide +kernel
theorem c300tr_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tr.values = true := by
  decide +kernel
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c300tl c300tr (by decide +kernel) c300tl_closed c300tr_closed
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 728689377
noncomputable def c301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x40c1fc33cccff33ff0f033f3000c3c30f3c030c
noncomputable def c301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff33c38c333ccc00e30380323334fcd0cc830e
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c301t⟩
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tl.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tr.values = true := by
  decide +kernel
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 728689437
noncomputable def c302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3ffc3cf3c3c0cf3f3c3fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330cc00e0c38f3300c8fcdff37ccd0304ccd0f34332
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c302t⟩
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tl.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tr.values = true := by
  decide +kernel
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 728689457
noncomputable def c303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc00ec0380323304ccdc0c80c1c004c01ccf0030f0c033c00070c1
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c303t⟩
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  decide +kernel
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 728689497
noncomputable def c304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333cc00ef33403230cc0c1fcf00010cf0030f0c3c3c3cf0ccd
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c304t⟩
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  decide +kernel
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 728689557
noncomputable def c305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc000433cfcf3cfcf3c3ff000c3c30fcc3c3c
noncomputable def c305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccc333ccccf30cc800e3334fcd00c830e
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c305t⟩
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tl.values = true := by
  decide +kernel
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tr.values = true := by
  decide +kernel
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 728697237
noncomputable def c306tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc37c30d3f00400c13c30400013c004f030000c3c0303c0300c01
noncomputable def c306tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f3cc3cfc00e0c0cf303300ccbc332cc3340032f00c8000e
noncomputable def c306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c306tl c306tr
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c306t⟩
theorem c306tl_closed : every (GhostNGram.checkLocal c306M c306S 2) c306tl.values = true := by
  decide +kernel
theorem c306tr_closed : every (GhostNGram.checkLocal c306M c306S 2) c306tr.values = true := by
  decide +kernel
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 2) c306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c306tl c306tr (by decide +kernel) c306tl_closed c306tr_closed
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 728697257
noncomputable def c307tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3040c01c3007cc01000070001000c0f0303c033c001
noncomputable def c307tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3cf0332000383033000cb003200c37030d0c3340332
noncomputable def c307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c307tl c307tr
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xf0fcc00), c307t⟩
theorem c307tl_closed : every (GhostNGram.checkLocal c307M c307S 2) c307tl.values = true := by
  decide +kernel
theorem c307tr_closed : every (GhostNGram.checkLocal c307M c307S 2) c307tr.values = true := by
  decide +kernel
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 2) c307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c307tl c307tr (by decide +kernel) c307tl_closed c307tr_closed
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 728697277
noncomputable def c308tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33400c100c37c30d000040c01000c0f0303c030fc01
noncomputable def c308tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f30c0cf30330c3cfc332000cbc03200cc8000e
noncomputable def c308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c308tl c308tr
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c308t⟩
theorem c308tl_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tl.values = true := by
  decide +kernel
theorem c308tr_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tr.values = true := by
  decide +kernel
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 2) c308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c308tl c308tr (by decide +kernel) c308tl_closed c308tr_closed
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 728697337
noncomputable def c309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf333fccf030f0cfc33ff00033f3000c3c30f3c0c0c
noncomputable def c309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30c38c333ccc0320cc8ccd030430d3f3400e
noncomputable def c309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c309tl c309tr
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c309t⟩
theorem c309tl_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tl.values = true := by
  decide +kernel
theorem c309tr_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tr.values = true := by
  decide +kernel
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c309tl c309tr (by decide +kernel) c309tl_closed c309tr_closed
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 728697357
noncomputable def c310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30400df333fcc0007ff0f033f3000c3c30f3c3f0c
noncomputable def c310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30c38c333ccc0320cc8ccd0c34f0d3f3400e
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c310t⟩
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tl.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tr.values = true := by
  decide +kernel
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 728697377
noncomputable def c311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30400df333fcc0007ff0f033f3000c3c30f3c3f0c
noncomputable def c311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff33c38c333ccc00e30380323334fcd0cc830e
noncomputable def c311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c311tl c311tr
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c311t⟩
theorem c311tl_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tl.values = true := by
  decide +kernel
theorem c311tr_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tr.values = true := by
  decide +kernel
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c311tl c311tr (by decide +kernel) c311tl_closed c311tr_closed
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 728697437
noncomputable def c312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3037c0d0307ffc000400dfcf3ff0f0f3f3000c3c30f3c3cfc
noncomputable def c312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330cc00e0c38f3300c8fcdff34ccd3c37f0df334332
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c312t⟩
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tl.values = true := by
  decide +kernel
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tr.values = true := by
  decide +kernel
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 728697457
noncomputable def c313tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30df0c34fc01ff00400c100007f001000c0f0303c0f00c01
noncomputable def c313tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3cc3033cc0cc30f300ccbc332cc3340032f00c8000e
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c313t⟩
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 2) c313tl.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 2) c313tr.values = true := by
  decide +kernel
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 2) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 728697477
noncomputable def c314tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x856e3e6173175bbb985cc856f3e626e215bbb989b85d6f3e626e175b8f985cc856e3e626e215b800058c5d6e3e626e21b480001800000000060167480001805d6e000163175bbb989b8
noncomputable def c314tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x175bcf9872d856f3e61cb575bbb9872d5d6e3e61cb615b8f9872d856eee61cb6b75807cc1dbace000f89400000032015d6f3e6173215bcf985cc0000003204410d8003e25
noncomputable def c314tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2292367066572) c314tll c314tlr
noncomputable def c314trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x800018380080000db2002001f31b6ebaf313e5d042bcc4f976b758000382baebcc3b976b75e27cc55002189f3156b75e1dcc550000ee621040004f988410021877315410af30ee5d
noncomputable def c314trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2ebaf313bf3042bcc4efceebaf30ebf3baea000efcc10a8003bf3042bcc3afcc008627cae2bace000120c00861dcae2002001f2b8ab75e1dcae2add789f2b8810d8000483
noncomputable def c314tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2986479176418) c314trl c314trr
noncomputable def c314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 16353345) c314tl c314tr
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x313e61dc00f93e61dcc0f98e627cc380018000), (unpackWindows 9 3 5 0x21b856ebadc10add7500215baeeb38000), c314t⟩
theorem c314tll_closed : every (GhostNGram.checkLocal c314M c314S 2) c314tll.values = true := by
  decide +kernel
theorem c314tlr_closed : every (GhostNGram.checkLocal c314M c314S 2) c314tlr.values = true := by
  decide +kernel
theorem c314tl_closed : every (GhostNGram.checkLocal c314M c314S 2) c314tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2292367066572) c314tll c314tlr (by decide +kernel) c314tll_closed c314tlr_closed
theorem c314trl_closed : every (GhostNGram.checkLocal c314M c314S 2) c314trl.values = true := by
  decide +kernel
theorem c314trr_closed : every (GhostNGram.checkLocal c314M c314S 2) c314trr.values = true := by
  decide +kernel
theorem c314tr_closed : every (GhostNGram.checkLocal c314M c314S 2) c314tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2986479176418) c314trl c314trr (by decide +kernel) c314trl_closed c314trr_closed
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 2) c314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 16353345) c314tl c314tr (by decide +kernel) c314tl_closed c314tr_closed
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 728697497
noncomputable def c315tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaa6ba8ea2c1d3a807a8b0aa6ba66a2c1d3ae99a8b0aa6a0001231d3a800048c00000000602a938000180764e0000602a9a807a8b0
noncomputable def c315tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x13548003d1d74eba8e9310000000320100000029c45d3ae99a4c4aa6a01e9311d3a807a4c4aa6ba669312a9aea3a4c4
noncomputable def c315tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2008679688368) c315tlll c315tllr
noncomputable def c315tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3356739aa6ba8e9895d3aea3a62500003d59ce6a9ae99a62503b2000f476a9a807a62574ea01e9895d3ae99a625
noncomputable def c315tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1354c74cd554d52cd33556754b34cd5503a6cd335567548f4cd55001da66ad340076a3ab4d4d523d335540e98f4cd55
noncomputable def c315tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74803001) c315tlrl c315tlrr
noncomputable def c315tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2702742404381) c315tll c315tlr
noncomputable def c315trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3a71d475540e9b351d554d531d47556754c751d5503a63d47555354b351d5503a71d335553548f51d559d523d47556754b351d55
noncomputable def c315trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x13548003aeb4d520000e0e754800038303b20000e0c007699a9da000800014380070000caa001c01ea7680076a3a9da
noncomputable def c315trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1879550821) c315trll c315trlr
noncomputable def c315trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2754c74caeb9d52cd32bac0e9b34caeb4d531d32bac0e98f4caeb03a6000ebad3548f4caeb9d523d32bad354b34caeb
noncomputable def c315trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xe9c751aeb03a6cd46bad354c751aeb9d531d46bad354b351aeb4d523d46bae7548f51aeb03a63d46bae754b351aeb
noncomputable def c315trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 62754441963) c315trrl c315trrr
noncomputable def c315tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2702742403819) c315trl c315trr
noncomputable def c315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2702817152341) c315tl c315tr
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1a8eb4cd007a8ea2cd447a8c74c66983d300018000), (unpackWindows 8 3 5 0x3b2e9d6a9a81d3001d3aa53548000), c315t⟩
theorem c315tlll_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tlll.values = true := by
  decide +kernel
theorem c315tllr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tllr.values = true := by
  decide +kernel
theorem c315tll_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2008679688368) c315tlll c315tllr (by decide +kernel) c315tlll_closed c315tllr_closed
theorem c315tlrl_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tlrl.values = true := by
  decide +kernel
theorem c315tlrr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tlrr.values = true := by
  decide +kernel
theorem c315tlr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74803001) c315tlrl c315tlrr (by decide +kernel) c315tlrl_closed c315tlrr_closed
theorem c315tl_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2702742404381) c315tll c315tlr (by decide +kernel) c315tll_closed c315tlr_closed
theorem c315trll_closed : every (GhostNGram.checkLocal c315M c315S 2) c315trll.values = true := by
  decide +kernel
theorem c315trlr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315trlr.values = true := by
  decide +kernel
theorem c315trl_closed : every (GhostNGram.checkLocal c315M c315S 2) c315trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1879550821) c315trll c315trlr (by decide +kernel) c315trll_closed c315trlr_closed
theorem c315trrl_closed : every (GhostNGram.checkLocal c315M c315S 2) c315trrl.values = true := by
  decide +kernel
theorem c315trrr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315trrr.values = true := by
  decide +kernel
theorem c315trr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 62754441963) c315trrl c315trrr (by decide +kernel) c315trrl_closed c315trrr_closed
theorem c315tr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2702742403819) c315trl c315trr (by decide +kernel) c315trl_closed c315trr_closed
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 2) c315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2702817152341) c315tl c315tr (by decide +kernel) c315tl_closed c315tr_closed
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 728697557
noncomputable def c316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x10307f3cf3f3ffcf3c3ff000c3c30fcc3c3c
noncomputable def c316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccc333ccccf30cc800e3334fcd00c830e
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c316t⟩
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tl.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tr.values = true := by
  decide +kernel
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 728697577
noncomputable def c317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30430df3f3ffc0007ff0f0f3f3000c3c30f3c3f3c
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fccfce30ccf33003830e3f340320cc8cce
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c317t⟩
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tl.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 728705237
noncomputable def c318tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33730cd3f00400c13c30400013c004f030000c3c0303c0300c01
noncomputable def c318tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f3cc3cfc30e0c0cf30330003bc00ef00c80332f0cc8030e
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c318t⟩
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tl.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tr.values = true := by
  decide +kernel
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 2) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 728705257
noncomputable def c319tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3040c01c3007cc01000070001000c0f0303c033c001
noncomputable def c319tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3cc030ec0c38303300ccb03320c3340032c00c8000e
noncomputable def c319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c319tl c319tr
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xf0fcc00), c319t⟩
theorem c319tl_closed : every (GhostNGram.checkLocal c319M c319S 2) c319tl.values = true := by
  decide +kernel
theorem c319tr_closed : every (GhostNGram.checkLocal c319M c319S 2) c319tr.values = true := by
  decide +kernel
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 2) c319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c319tl c319tr (by decide +kernel) c319tl_closed c319tr_closed
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 728705277
noncomputable def c320tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc800c10c33730cd000040c01000c0f0303c030fc01
noncomputable def c320tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f30c0cf30330c3cc030e00ccbc3320003bc30e
noncomputable def c320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c320tl c320tr
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c320t⟩
theorem c320tl_closed : every (GhostNGram.checkLocal c320M c320S 2) c320tl.values = true := by
  decide +kernel
theorem c320tr_closed : every (GhostNGram.checkLocal c320M c320S 2) c320tr.values = true := by
  decide +kernel
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 2) c320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c320tl c320tr (by decide +kernel) c320tl_closed c320tr_closed
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 728705297
noncomputable def c321tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3340c0100307c0cd3c033f00c000c330303c0c00001
noncomputable def c321tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f3f00cc30330c3cc000e00cc8f332fccc8030e
noncomputable def c321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c321tl c321tr
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c321t⟩
theorem c321tl_closed : every (GhostNGram.checkLocal c321M c321S 2) c321tl.values = true := by
  decide +kernel
theorem c321tr_closed : every (GhostNGram.checkLocal c321M c321S 2) c321tr.values = true := by
  decide +kernel
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 2) c321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c321tl c321tr (by decide +kernel) c321tl_closed c321tr_closed
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 728705337
noncomputable def c322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf333fccf030f0cfc33ff00033f3000c3c30f3c0c0c
noncomputable def c322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcc30e30ccf3300c83320304ccd3f3400e
noncomputable def c322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c322tl c322tr
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c322t⟩
theorem c322tl_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tl.values = true := by
  decide +kernel
theorem c322tr_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tr.values = true := by
  decide +kernel
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c322tl c322tr (by decide +kernel) c322tl_closed c322tr_closed
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 728705357
noncomputable def c323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x10307f0cf333fccf3c3ff000c3c30fcc3c0c
noncomputable def c323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcc30e30ccf3300c83323c34ccd3f3400e
noncomputable def c323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c323tl c323tr
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c323t⟩
theorem c323tl_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tl.values = true := by
  decide +kernel
theorem c323tr_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tr.values = true := by
  decide +kernel
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c323tl c323tr (by decide +kernel) c323tl_closed c323tr_closed
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 728705377
noncomputable def c324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30400df333fcc0007ff0f033f3000c3c30f3c3f0c
noncomputable def c324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fccf0e30ccf330038c0e3f340320cc830e
noncomputable def c324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c324tl c324tr
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c324t⟩
theorem c324tl_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tl.values = true := by
  decide +kernel
theorem c324tr_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tr.values = true := by
  decide +kernel
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c324tl c324tr (by decide +kernel) c324tl_closed c324tr_closed
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 728705437
noncomputable def c325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccd3037c0d0307ffc000400dfcf3ff0f0f3f3000c3c30f3c3cfc
noncomputable def c325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330ccf0efc38f33f03800e30380323f37fcd0cc830e
noncomputable def c325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c325tl c325tr
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c325t⟩
theorem c325tl_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tl.values = true := by
  decide +kernel
theorem c325tr_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tr.values = true := by
  decide +kernel
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c325tl c325tr (by decide +kernel) c325tl_closed c325tr_closed
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 728705457
noncomputable def c326tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cdcc334fc01ff00400c100007f001000c0f0303c0f00c01
noncomputable def c326tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3cc3033cc0cc30f300038030ef00c80332f0ccbc30e
noncomputable def c326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c326tl c326tr
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c326t⟩
theorem c326tl_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tl.values = true := by
  decide +kernel
theorem c326tr_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tr.values = true := by
  decide +kernel
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 2) c326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c326tl c326tr (by decide +kernel) c326tl_closed c326tr_closed
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 728705477
noncomputable def c327tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x3100400007e4704012d78c35555640b5e35555559001366470e7e60485991c38b7c2d78c000356410849000003000000000000c00b1c9000003004216400002c30b5e300355590
noncomputable def c327tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x64b5c00d5923592d70d55648d0004dc39f9194000470e99a8500041c3a66a14485956470e2d42165591c38b448590e470e2d64b1c0003909404210000e42542164391c38b400000e471041
noncomputable def c327tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 200721) c327tll c327tlr
noncomputable def c327trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x8592d55647178012191c3a66600000e99a4d08000039f91c4e8592c356471780010000021328592c391c5ce800003a6693128592c00001c08000400000c0e8592c00e4707a164b5647173a
noncomputable def c327trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x4210000d99300485c39f664d92d70039237364b5c35648dcd92d75559237364b1c0000240c0421000009030004000e485c8000439f921720004000e47218001370e9996b
noncomputable def c327tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 4542225950310) c327trl c327trr
noncomputable def c327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 442928523994253) c327tl c327tr
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 6 0x70e98e7e455590356400391c39f56470391c55554355500356470e0000c0000), (unpackWindows 11 3 6 0x4210048508591216592d70004c00108592d92c7000100000), c327t⟩
theorem c327tll_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tll.values = true := by
  decide +kernel
theorem c327tlr_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tlr.values = true := by
  decide +kernel
theorem c327tl_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 200721) c327tll c327tlr (by decide +kernel) c327tll_closed c327tlr_closed
theorem c327trl_closed : every (GhostNGram.checkLocal c327M c327S 2) c327trl.values = true := by
  decide +kernel
theorem c327trr_closed : every (GhostNGram.checkLocal c327M c327S 2) c327trr.values = true := by
  decide +kernel
theorem c327tr_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 4542225950310) c327trl c327trr (by decide +kernel) c327trl_closed c327trr_closed
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 2) c327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 442928523994253) c327tl c327tr (by decide +kernel) c327tl_closed c327tr_closed
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 728705497
noncomputable def c328tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8a638ae2ac1d788078ab08a638662ac1d78e198ab08a620001231d78800048c00000000602293800018075ce00006022988078ab0
noncomputable def c328tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x13148003c1d75e38ae1350000000320100000029c45d78e1984d48a6201e1351d7880784d48a638661352298e2b84d4
noncomputable def c328tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2025314814640) c328tlll c328tllr
noncomputable def c328tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f14b30cc45bc523c331140eb8f0cc454c52cc33114000571273903ae000f0740000f127390000cc49ce53148f0cc45
noncomputable def c328tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xebb315c4503ae3c57115314b315c45bc52cc571153148f15c454c535c33116f14d70cc4503af5c33116f148f15c45
noncomputable def c328tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63270079557) c328tlrl c328tlrr
noncomputable def c328tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3235318348829) c328tll c328tlr
noncomputable def c328trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1c0002ea9d78e1986268a638ae1899d78e2b86268a6201e1899d788078626bc535c571140ebd715c450008000143a298e198626
noncomputable def c328trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x131480038e34c520000e0ef14800038303ae0000e0c007619895e001d8662f2800762b8bca001c01e257800762b895e
noncomputable def c328trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1879542730) c328trll c328trlr
noncomputable def c328trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f14d70c8e3bc52cc3238c0ebb30c8e34c535c3238c0eb8f0c8e303ae000e38d3148f0c8e3bc523c3238d314b30c8e3
noncomputable def c328trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xebd7158e303aecc5638d314d7158e3bc535c5638d314b3158e34c523c5638ef148f158e303ae3c5638ef14b3158e3
noncomputable def c328trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63307827427) c328trrl c328trrr
noncomputable def c328tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3235318348003) c328trl c328trr
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311264300101) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x18ae30cc0078ae2acc5478ad70c66183c300018000), (unpackWindows 7 3 5 0x75dd78c531001d78a53148000), c328t⟩
theorem c328tlll_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tlll.values = true := by
  decide +kernel
theorem c328tllr_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tllr.values = true := by
  decide +kernel
theorem c328tll_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2025314814640) c328tlll c328tllr (by decide +kernel) c328tlll_closed c328tllr_closed
theorem c328tlrl_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tlrl.values = true := by
  decide +kernel
theorem c328tlrr_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tlrr.values = true := by
  decide +kernel
theorem c328tlr_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63270079557) c328tlrl c328tlrr (by decide +kernel) c328tlrl_closed c328tlrr_closed
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3235318348829) c328tll c328tlr (by decide +kernel) c328tll_closed c328tlr_closed
theorem c328trll_closed : every (GhostNGram.checkLocal c328M c328S 2) c328trll.values = true := by
  decide +kernel
theorem c328trlr_closed : every (GhostNGram.checkLocal c328M c328S 2) c328trlr.values = true := by
  decide +kernel
theorem c328trl_closed : every (GhostNGram.checkLocal c328M c328S 2) c328trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1879542730) c328trll c328trlr (by decide +kernel) c328trll_closed c328trlr_closed
theorem c328trrl_closed : every (GhostNGram.checkLocal c328M c328S 2) c328trrl.values = true := by
  decide +kernel
theorem c328trrr_closed : every (GhostNGram.checkLocal c328M c328S 2) c328trrr.values = true := by
  decide +kernel
theorem c328trr_closed : every (GhostNGram.checkLocal c328M c328S 2) c328trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63307827427) c328trrl c328trrr (by decide +kernel) c328trrl_closed c328trrr_closed
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3235318348003) c328trl c328trr (by decide +kernel) c328trl_closed c328trr_closed
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 2) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311264300101) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 728705557
noncomputable def c329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x7f3cf3f3ffcf3c3ff000c3c30fcc3c3c
noncomputable def c329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccc333ccccf30cc800e3334fcd00c830e
noncomputable def c329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c329tl c329tr
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c329t⟩
theorem c329tl_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tl.values = true := by
  decide +kernel
theorem c329tr_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tr.values = true := by
  decide +kernel
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c329tl c329tr (by decide +kernel) c329tl_closed c329tr_closed
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 728705577
noncomputable def c330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30430df3f3ffc0007ff0f0f3f3000c3c30f3c3f3c
noncomputable def c330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fccfce30ccf33003830e3f340320cc8cce
noncomputable def c330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c330tl c330tr
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c330t⟩
theorem c330tl_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tl.values = true := by
  decide +kernel
theorem c330tr_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tr.values = true := by
  decide +kernel
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c330tl c330tr (by decide +kernel) c330tl_closed c330tr_closed
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 2008713217
noncomputable def c331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cc10c073010304001c007c3000c303003c0c01
noncomputable def c331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f30f0338c33303c0f20038032cf04ccdc0cb00e
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c331t⟩
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tl.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tr.values = true := by
  decide +kernel
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 3288713217
noncomputable def c332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f00c800e30cc0c100c3c300004ccd
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c332t⟩
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  decide +kernel
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 4568713217
noncomputable def c333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330f303c30f003b03203c8c3333340c1c30400100c3c30c004032
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c333t⟩
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  decide +kernel
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 8408713217
noncomputable def c334tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc10c334fff03f3c0f3f000004f3303fcc00c30000c0f0303f0c0f0f0
noncomputable def c334tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c0f0f0f0cc33330fccc000e0303800320cf343fcd030c83033
noncomputable def c334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c334tl c334tr
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c334t⟩
theorem c334tl_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tl.values = true := by
  decide +kernel
theorem c334tr_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tr.values = true := by
  decide +kernel
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 2) c334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c334tl c334tr (by decide +kernel) c334tl_closed c334tr_closed
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part114
