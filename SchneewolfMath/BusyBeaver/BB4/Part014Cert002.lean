import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part014
noncomputable def c243M : Machine 4 := unpackMachine4 18485441267
noncomputable def c243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00cc3f00f8c3e300c30100c80cc00000c000040f2
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c243t⟩
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  decide +kernel
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 18485441287
noncomputable def c244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30fcc0300f8c3ef00c30100c80cc00000c000040f2
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c244t⟩
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  decide +kernel
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 18485441327
noncomputable def c245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf80320cc80f2033000100003000300301
noncomputable def c245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfccc3f30cc3ff00cf030cf8f3e300ff03
noncomputable def c245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c245tl c245tr
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c245t⟩
theorem c245tl_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tl.values = true := by
  decide +kernel
theorem c245tr_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tr.values = true := by
  decide +kernel
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c245tl c245tr (by decide +kernel) c245tl_closed c245tr_closed
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 18485441347
noncomputable def c246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00cc3f00f8c3e300c30100c80cc00000c000040f2
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c246t⟩
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  decide +kernel
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 18485441367
noncomputable def c247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f833203c803e000430100000c00330032
noncomputable def c247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f330fcc330fcf033cf8c03f00ff03
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c247t⟩
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tl.values = true := by
  decide +kernel
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tr.values = true := by
  decide +kernel
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 18485441387
noncomputable def c248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f833203c803e000430100000c00330032
noncomputable def c248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfccc3f30cc3f0c0cf033cf8c03f00ff03
noncomputable def c248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c248tl c248tr
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c248t⟩
theorem c248tl_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tl.values = true := by
  decide +kernel
theorem c248tr_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tr.values = true := by
  decide +kernel
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c248tl c248tr (by decide +kernel) c248tl_closed c248tr_closed
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 18485441467
noncomputable def c249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00cc3f00f8c3e300c30100c80fc00000c000040f2
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c249t⟩
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  decide +kernel
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 18485441487
noncomputable def c250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00cc3f00f8c3e300c30100c80fc00000c000040f2
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c250t⟩
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  decide +kernel
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 18485441527
noncomputable def c251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc040323ff3ffc0004cfcf3f03c000000c003f03fc
noncomputable def c251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fcc03f00cc3e0fc803ef0f8c3f
noncomputable def c251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c251tl c251tr
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c251t⟩
theorem c251tl_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tl.values = true := by
  decide +kernel
theorem c251tr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tr.values = true := by
  decide +kernel
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c251tl c251tr (by decide +kernel) c251tl_closed c251tr_closed
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 18485441567
noncomputable def c252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c83f20c07ffc00040320ff0cfcf3f03c000000c003f0ffc
noncomputable def c252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff30ffc3ff3ffffe300c3fe30fbc3e3ffbc03
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c252t⟩
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tl.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tr.values = true := by
  decide +kernel
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 18485441587
noncomputable def c253tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80010c04cfc00000c003f3cfc
noncomputable def c253tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf833e3cf8c3e03c83f200fbc3e
noncomputable def c253tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c253tll c253tlr
noncomputable def c253trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0c3c33f0ccc3f00cf03fc0fcc3
noncomputable def c253trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0fcf3ffcffcff
noncomputable def c253tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c253trl c253trr
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c253t⟩
theorem c253tll_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tll.values = true := by
  decide +kernel
theorem c253tlr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tlr.values = true := by
  decide +kernel
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c253tll c253tlr (by decide +kernel) c253tll_closed c253tlr_closed
theorem c253trl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253trl.values = true := by
  decide +kernel
theorem c253trr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253trr.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c253trl c253trr (by decide +kernel) c253trl_closed c253trr_closed
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 22325537207
noncomputable def c254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3307cc13c04301cc07f01c007cc000070c000000c03303c01
noncomputable def c254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300cc3f00f80f2c3cb03e00c80fdc3f4f3d0cf733dfcf7032
noncomputable def c254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c254tl c254tr
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c254t⟩
theorem c254tl_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tl.values = true := by
  decide +kernel
theorem c254tr_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tr.values = true := by
  decide +kernel
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c254tl c254tr (by decide +kernel) c254tl_closed c254tr_closed
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 1851841207
noncomputable def c255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cbc0100cb00100030000004c01
noncomputable def c255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc03303c03ec3c8cf2f3cb03e
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c255t⟩
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tl.values = true := by
  decide +kernel
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tr.values = true := by
  decide +kernel
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 3131841207
noncomputable def c256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03f03ef3c803e300c0f2c3cb001000000100c8cf2
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c256t⟩
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  decide +kernel
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 14651849207
noncomputable def c257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcbc013037c0d00070010003000f000c01
noncomputable def c257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fc0f8c0330ffcf203cb0f233c803e
noncomputable def c257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c257tl c257tr
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c257t⟩
theorem c257tl_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tl.values = true := by
  decide +kernel
theorem c257tr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tr.values = true := by
  decide +kernel
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c257tl c257tr (by decide +kernel) c257tl_closed c257tr_closed
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 14651857207
noncomputable def c258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fcc0330fc03e33cbcf2c0f80f2f034032c004000f00000130370f2
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c258t⟩
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  decide +kernel
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 14651865207
noncomputable def c259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cbc0d00cb0010003c000004c0d
noncomputable def c259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcc0330fc03ec3c8cf2f3cb03e
noncomputable def c259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c259tl c259tr
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c259t⟩
theorem c259tl_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tl.values = true := by
  decide +kernel
theorem c259tr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tr.values = true := by
  decide +kernel
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c259tl c259tr (by decide +kernel) c259tl_closed c259tr_closed
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 14651897207
noncomputable def c260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0f200f8c030034c0d0003c000004032
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c260t⟩
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  decide +kernel
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 14651905207
noncomputable def c261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03c803e300cc0d0003c000004032
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c261t⟩
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  decide +kernel
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 14651913207
noncomputable def c262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30fc00303c803e300c00d3037c000000c000004032
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c262t⟩
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  decide +kernel
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 14651937207
noncomputable def c263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303230f7c3d00cb0010003c000007c01
noncomputable def c263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcc0330fc03ec3c8cf2f3cb03e
noncomputable def c263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c263tl c263tr
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c263t⟩
theorem c263tl_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tl.values = true := by
  decide +kernel
theorem c263tr_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tr.values = true := by
  decide +kernel
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c263tl c263tr (by decide +kernel) c263tl_closed c263tr_closed
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 15931841207
noncomputable def c264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f300cc3f00f8cf2f3cb03e03c8032c0cb0010000001f0070f2
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c264t⟩
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  decide +kernel
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 14658369247
noncomputable def c265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3f03c8c3d00c8c030c040cc0007c000000c00030003d
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c265t⟩
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  decide +kernel
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 14658369367
noncomputable def c266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0403df3000cc0007f000303c000000c003c00cc0
noncomputable def c266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3f330c03f30fc0f2300c0320cf4f3d0cc8f03
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c266t⟩
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tl.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tr.values = true := by
  decide +kernel
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 14658369447
noncomputable def c267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3f03c8c3d00c8c030c040fc0007c000000c00030003d
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c267t⟩
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  decide +kernel
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 14696777207
noncomputable def c268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33040c1c3070010000c000004c01
noncomputable def c268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc0300fc03ec0f4032c0cb03e
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c268t⟩
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tl.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tr.values = true := by
  decide +kernel
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 14699977207
noncomputable def c269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc8ffdfff7cfd03f4cfd0ff4c3d0f0403d00040003003c000307c3d
noncomputable def c269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3f300cffefffbc03f3f80fe33f8c3ef0c803ef0f83fe
noncomputable def c269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c269tl c269tr
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c269t⟩
theorem c269tl_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tl.values = true := by
  decide +kernel
theorem c269tr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tr.values = true := by
  decide +kernel
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c269tl c269tr (by decide +kernel) c269tl_closed c269tr_closed
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 14677585207
noncomputable def c270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f433df30000100f4f00fc03c000000c000c00cc0
noncomputable def c270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfccc300fcc3f0338c0300c833203c8f03
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c270t⟩
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tl.values = true := by
  decide +kernel
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tr.values = true := by
  decide +kernel
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 14680785207
noncomputable def c271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30fc0ce00c80f2300c30100f7c000000c000004c3d
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c271t⟩
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  decide +kernel
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 14683985207
noncomputable def c272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d0cf7cc0000403d3c03f000000c00f000cc0
noncomputable def c272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfccc300fcc3f0338c0300c833203c8f03
noncomputable def c272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c272tl c272tr
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c272t⟩
theorem c272tl_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tl.values = true := by
  decide +kernel
theorem c272tr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tr.values = true := by
  decide +kernel
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c272tl c272tr (by decide +kernel) c272tl_closed c272tr_closed
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 14687185207
noncomputable def c273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf4f3d000403d30f7f003303c000000c003c03cc0
noncomputable def c273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3f330c03f30fcc030c0c0ce0cc80f2000cf03
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c273t⟩
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tl.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tr.values = true := by
  decide +kernel
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 14712785207
noncomputable def c274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30fc0fe00c80f2300c3c100f7c000000c000004c3d
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c274t⟩
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  decide +kernel
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 14719185207
noncomputable def c275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf4f3d00f7fc00004c3df303f003303c000000c003c00fc0
noncomputable def c275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfcf3f00fc3c33f0cc3f3c0cc030c0c0fe0cc80f2000ccc3
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c275t⟩
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tl.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tr.values = true := by
  decide +kernel
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 21058249247
noncomputable def c276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30fc03203c8c03000430100000c0033000d
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c276t⟩
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  decide +kernel
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 21058257247
noncomputable def c277t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30fc03203c8c03000430100000c0033000d
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c277t⟩
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  decide +kernel
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 21058265247
noncomputable def c278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30fc03203c8c03000430100000c0033000d
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c278t⟩
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  decide +kernel
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 21058329247
noncomputable def c279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3f00c80f2300c0010c040c00000c00033003d
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c279t⟩
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  decide +kernel
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 21058345247
noncomputable def c280t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30fcc0330c80f2f00c30100f40cc00000c00004032
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c280t⟩
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  decide +kernel
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 21064641267
noncomputable def c281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30fc0f20038c03000430100000c00330032
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c281t⟩
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  decide +kernel
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 21099841267
noncomputable def c282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30fcc0303c803ef00c30100c80cc00000c00004c32
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c282t⟩
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  decide +kernel
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 21058257427
noncomputable def c283tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303013000403010000700fc303f30001cc0f0c0c00c0f000c000000f000c030000fc
noncomputable def c283tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0ff303f000fcc0f20c00f003f003c80032c00c8300d0cc073301cc03700f2
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49921) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c283t⟩
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tl.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tr.values = true := by
  decide +kernel
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 2) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49921) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 21058249447
noncomputable def c284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0730100070013004cc003f00c00003000c3030fc
noncomputable def c284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303f30ff0f2300c03f00cb032303430dcc340f2
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c284t⟩
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tl.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tr.values = true := by
  decide +kernel
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 21058257447
noncomputable def c285tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3030130c04c00100007000100c0400fcc03f300c00000000c030300c0fc
noncomputable def c285tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303fcc0fc003f303c83003c00ff0032003cb300dccc04300d000cb00f2
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13057) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c285t⟩
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tl.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tr.values = true := by
  decide +kernel
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 2) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13057) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 21058265447
noncomputable def c286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33013c04001c00430133000fc00000c0c3030fc
noncomputable def c286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcc0300ff03fc0c80f20c3730d00cb0f2
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c286t⟩
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tl.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tr.values = true := by
  decide +kernel
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 21058289447
noncomputable def c287tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc330003cc0f00c0000300030030c0
noncomputable def c287tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc034f01003430100070013007301
noncomputable def c287tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c287tll c287tlr
noncomputable def c287trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f20ccb33203c80320c3730d3c37032
noncomputable def c287trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc33fccff03f3c0ccc300fcc3f
noncomputable def c287tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c287trl c287trr
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c287t⟩
theorem c287tll_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tll.values = true := by
  decide +kernel
theorem c287tlr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tlr.values = true := by
  decide +kernel
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c287tll c287tlr (by decide +kernel) c287tll_closed c287tlr_closed
theorem c287trl_closed : every (GhostNGram.checkLocal c287M c287S 1) c287trl.values = true := by
  decide +kernel
theorem c287trr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287trr.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c287trl c287trr (by decide +kernel) c287trl_closed c287trr_closed
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 21058329447
noncomputable def c288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3f00c80f2300c0010c040c00003c0003f0c3d
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c288t⟩
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  decide +kernel
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 21058345447
noncomputable def c289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40010c04cfc00000c003f3cfc
noncomputable def c289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcc0300cbc3203cbc03
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c289t⟩
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tl.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tr.values = true := by
  decide +kernel
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 21064641467
noncomputable def c290tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3030130c04c00100007000100c0400fcc03f300c00000000c030300c0fc
noncomputable def c290tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303fcc0fc003fcc0383003c00ff00f2303cb0032ccc040032003c8300e
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13057) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c290t⟩
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tl.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tr.values = true := by
  decide +kernel
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 2) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13057) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 21071041467
noncomputable def c291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3f303b003300c30100c80fc00000c000040f2
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c291t⟩
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  decide +kernel
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 21077441467
noncomputable def c292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3f300c0f2303bc0300c80010c0403c00000c003f0c32
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c292t⟩
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  decide +kernel
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 21099841467
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80010c04cfc00000c003f3cfc
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcc0303c8c3ef0fbc03
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 21103041467
noncomputable def c294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3f30f8c03f00c30100c80fc00000c000040f2
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c294t⟩
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  decide +kernel
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 22373569207
noncomputable def c295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd0c040c100f43c00000c000300001
noncomputable def c295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff00fcc3f33fc03e00c80f20fc8c03
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c295t⟩
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tl.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tr.values = true := by
  decide +kernel
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 22376641207
noncomputable def c296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03fc0fb03200f8c0333040c1c30700100000013004032
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c296t⟩
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  decide +kernel
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 22379969207
noncomputable def c297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3203f43fd00c830100003c000040c1
noncomputable def c297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33ffc030fc803e300c03f
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c297t⟩
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tl.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tr.values = true := by
  decide +kernel
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 706289367
noncomputable def c298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3330340320030000f000001
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c298t⟩
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 1) c298t.values = true := by
  decide +kernel
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 706289387
noncomputable def c299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccc0d00c803300300010000c00f00000d
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c299t⟩
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  decide +kernel
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 3266289527
noncomputable def c300tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0333003cc00fc000f0033c000cc030c003c0000c000c0000000c0000c000cc000cc00
noncomputable def c300tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccff00ffc033f000fc0c3f003fc03c30030c0cc30300c03fc0000c030300f3c0
noncomputable def c300tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212736) c300tlll c300tllr
noncomputable def c300tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff333fc3cff0c3fc00ff303fc0cff330fc3f0f030fcc30f0c03c3c0f00c3c330f0f0fc
noncomputable def c300tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3330130c04330100c073001330070301300040001c00073ffc33ff03ffc3fff03001
noncomputable def c300tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200700) c300tlrl c300tlrr
noncomputable def c300tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196668) c300tll c300tlr
noncomputable def c300trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0c373c0d00c34cc0d030370c0d0f034300dc0034c00dcfc070f0133c043f0100037300d
noncomputable def c300trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30c32300c80c32000c8c3cd33f370032cfc34cf0d0fc340f0d0cc37330dc3c34c0cd
noncomputable def c300trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c300trll c300trlr
noncomputable def c300trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcccc3c33cf0cc3033c3fc8cff2cc0ccc3f200fcb03f2c03cb0332c3cc800f2303c80ff2
noncomputable def c300trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fcfccf3c3fcfcc33f3c0f0c33c33cfcc03c3ff30c03c30f30fccf3f330cfcc3c0f
noncomputable def c300trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209715) c300trrl c300trrr
noncomputable def c300tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c300trl c300trr
noncomputable def c300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3841) c300tl c300tr
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3c3f0cc00), (unpackWindows 5 3 2 0x330ccc00), c300t⟩
theorem c300tlll_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tlll.values = true := by
  decide +kernel
theorem c300tllr_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tllr.values = true := by
  decide +kernel
theorem c300tll_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212736) c300tlll c300tllr (by decide +kernel) c300tlll_closed c300tllr_closed
theorem c300tlrl_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tlrl.values = true := by
  decide +kernel
theorem c300tlrr_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tlrr.values = true := by
  decide +kernel
theorem c300tlr_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200700) c300tlrl c300tlrr (by decide +kernel) c300tlrl_closed c300tlrr_closed
theorem c300tl_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196668) c300tll c300tlr (by decide +kernel) c300tll_closed c300tlr_closed
theorem c300trll_closed : every (GhostNGram.checkLocal c300M c300S 2) c300trll.values = true := by
  decide +kernel
theorem c300trlr_closed : every (GhostNGram.checkLocal c300M c300S 2) c300trlr.values = true := by
  decide +kernel
theorem c300trl_closed : every (GhostNGram.checkLocal c300M c300S 2) c300trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c300trll c300trlr (by decide +kernel) c300trll_closed c300trlr_closed
theorem c300trrl_closed : every (GhostNGram.checkLocal c300M c300S 2) c300trrl.values = true := by
  decide +kernel
theorem c300trrr_closed : every (GhostNGram.checkLocal c300M c300S 2) c300trrr.values = true := by
  decide +kernel
theorem c300trr_closed : every (GhostNGram.checkLocal c300M c300S 2) c300trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209715) c300trrl c300trrr (by decide +kernel) c300trrl_closed c300trrr_closed
theorem c300tr_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c300trl c300trr (by decide +kernel) c300trl_closed c300trr_closed
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 2) c300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3841) c300tl c300tr (by decide +kernel) c300tl_closed c300tr_closed
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 4546289527
noncomputable def c301tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x2d054878f74d0010b3dd6604000011921e64b0b4153dd3dd342d054278f74d0000021e6521000001981a4841054d00000200000000000080042c700000200000002799484000040027992c
noncomputable def c301tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x42d721e648800000000021005054d64878f6410b5cf759220042d709e6488041535d3dd3d91054d78f74f6410b41d3dd655042d078f7595410b40009e6551054d00278f64
noncomputable def c301tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1146922360896) c301tll c301tlr
noncomputable def c301trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x421e64b4a00011981a2d28010b79921e5d0001000002c28000409e64b4a00011e66068b4b41500009e350000206921004010b00009e1d00011d66068b4010b75921e5d
noncomputable def c301trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x10b7598176b0042de6605dacb41521e64d230042c009e419c010b648790672d0540000342cb4153dd64d2310b41d64855e842d07992157a0042c00001c0cb41509e64d23
noncomputable def c301tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 73461120669050) c301trl c301trr
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2039776257) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 6 0x1e66075981921e00279e3dd74f75981a21e6427993dd64878f09e3cf74f79921d648000080000), (unpackWindows 5 3 6 0xb41510b40010b000100000), c301t⟩
theorem c301tll_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tll.values = true := by
  decide +kernel
theorem c301tlr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tlr.values = true := by
  decide +kernel
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1146922360896) c301tll c301tlr (by decide +kernel) c301tll_closed c301tlr_closed
theorem c301trl_closed : every (GhostNGram.checkLocal c301M c301S 2) c301trl.values = true := by
  decide +kernel
theorem c301trr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301trr.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 73461120669050) c301trl c301trr (by decide +kernel) c301trl_closed c301trr_closed
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 2) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2039776257) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 16066289527
noncomputable def c302tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x225629458e12b700528a4000916522912b745948a4000029458400003291610000000004008938000100724e000040000200528a4
noncomputable def c302tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16e4ca2ca2d0112000a4756e4800291d011328b28b40004a2c2012256ca458e1c95b29163800000008804000522c201
noncomputable def c302tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1964287268408) c302tll c302tlr
noncomputable def c302trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x12b7000048a225748b1d45c95d22c75100080001228895ca2c7515b9348b28b4895800274972560009d25c95ca2c751
noncomputable def c302trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16e4c5945c70112014971d6e480525c70113165171c04480003834adc29452c800232914b24adcca452c96e48000383
noncomputable def c302tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 547689650) c302trl c302trr
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18473994797) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x8b2801499488a51a45928b00010000), (unpackWindows 7 3 5 0x95b9c95912b5b9202240020000), c302t⟩
theorem c302tll_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tll.values = true := by
  decide +kernel
theorem c302tlr_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tlr.values = true := by
  decide +kernel
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1964287268408) c302tll c302tlr (by decide +kernel) c302tll_closed c302tlr_closed
theorem c302trl_closed : every (GhostNGram.checkLocal c302M c302S 2) c302trl.values = true := by
  decide +kernel
theorem c302trr_closed : every (GhostNGram.checkLocal c302M c302S 2) c302trr.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 547689650) c302trl c302trr (by decide +kernel) c302trl_closed c302trr_closed
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 2) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18473994797) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 709489547
noncomputable def c303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33303403200380010003c0000f00c1
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c303t⟩
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  decide +kernel
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 712689547
noncomputable def c304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33303403200380010003c0000f00c1
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c304t⟩
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  decide +kernel
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 715889547
noncomputable def c305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33303403200380010003c0000f00c1
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c305t⟩
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  decide +kernel
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 719089547
noncomputable def c306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc33303403200380010307c000000c0000f000d
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c306t⟩
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  decide +kernel
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 725489547
noncomputable def c307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33303403200380010003c0000f00c1
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c307t⟩
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  decide +kernel
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 728689547
noncomputable def c308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33303403200380010003c0000f00c1
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c308t⟩
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  decide +kernel
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 731889547
noncomputable def c309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33303403200380010003c0000f00c1
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c309t⟩
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  decide +kernel
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 735089547
noncomputable def c310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc33303403200380010307c000000c0000f000d
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c310t⟩
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  decide +kernel
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 741489547
noncomputable def c311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30cc00d303403200f00010000c00f0000c1
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c311t⟩
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  decide +kernel
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 744689547
noncomputable def c312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc03ec0f80323304c0dc0c80c1c004c01c0f0000f00003c00070c1
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c312t⟩
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  decide +kernel
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 751089547
noncomputable def c313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33303403200f80010003c0000f00c1
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c313t⟩
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  decide +kernel
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 760689547
noncomputable def c314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33303403200f80010003c0000f00c1
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c314t⟩
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  decide +kernel
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 767089547
noncomputable def c315tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf0001f0f033c3cf3cc000f03000003c00fc00c3c
noncomputable def c315tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cccf30cf8c333ccc0320cc80cd3034f0d333403e
noncomputable def c315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c315tl c315tr
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c315t⟩
theorem c315tl_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tl.values = true := by
  decide +kernel
theorem c315tr_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tr.values = true := by
  decide +kernel
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c315tl c315tr (by decide +kernel) c315tl_closed c315tr_closed
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 1986289567
noncomputable def c316tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0010c03730010000430013c004003c300f3c00000000c0003c003c03c
noncomputable def c316tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00ffc03f3033fc3c830330c03c30f2cc3cbc032000c8c032003c8f0f2
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c316t⟩
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tl.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tr.values = true := by
  decide +kernel
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 2) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 3266289567
noncomputable def c317tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3300d000cbc001c0004c0010c034c03cf00f0003c00000f000c00f00001
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00ffc03c300ffc3c83033cc03c30f2cc3c8c0f2003cb00f2f03c8f0f2
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c317t⟩
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tl.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 2) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 4546289567
noncomputable def c318tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c8300dcc0340032300f3c03c00000f000000f00001
noncomputable def c318tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc03f30330c03cf00f3c3cbf0f2003c830f2cc3c83033
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c318t⟩
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tl.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tr.values = true := by
  decide +kernel
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 2) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 5826289567
noncomputable def c319t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cc300f003c8300d000c8c03300034003c0000730000000030003c000c00d
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c319t⟩
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 2) c319t.values = true := by
  decide +kernel
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 8386289567
noncomputable def c320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00c80f230cc0010003c0000f0c0d
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c320t⟩
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  decide +kernel
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 9666289567
noncomputable def c321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03203c8c33000400d0003c0000f0c0d
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c321t⟩
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  decide +kernel
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 12226289567
noncomputable def c322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303c03300c80f230cc0010037c000000c0000f0c0d
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c322t⟩
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  decide +kernel
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 14786289567
noncomputable def c323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00c80f230cc0010003c0000f0c0d
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c323t⟩
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  decide +kernel
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 16066289567
noncomputable def c324tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300d3c007f0010c037c03c00000f000000f00001
noncomputable def c324tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0ff30330c0fff0f2f00c800f23c3c83033
noncomputable def c324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c324tl c324tr
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcfcc3f00), c324t⟩
theorem c324tl_closed : every (GhostNGram.checkLocal c324M c324S 2) c324tl.values = true := by
  decide +kernel
theorem c324tr_closed : every (GhostNGram.checkLocal c324M c324S 2) c324tr.values = true := by
  decide +kernel
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 2) c324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c324tl c324tr (by decide +kernel) c324tl_closed c324tr_closed
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 21186289567
noncomputable def c325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff30cc0f20fc8c3f30343fc000403c0003c0003f0032
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c325t⟩
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  decide +kernel
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 725505207
noncomputable def c326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3300c800e0004000f000c0d
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c326t⟩
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  decide +kernel
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 735105207
noncomputable def c327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0320038033000400d0000c00f000c0d
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c327t⟩
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  decide +kernel
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 3317505207
noncomputable def c328tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x11327aa905344c9eaa41000127a8804044800291d8312000a4748980a4f530a260293d4c189380001000000000040089380001000000293d4400000002201
noncomputable def c328tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x112014a0fd344805283fa268293d2a8044800038383120000e0d30600527a60008293d2a9306000048aa2600009924002000048a00080149e9889a0a4f4aa
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590558013001) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xa4293c0010000), (unpackWindows 10 3 5 0x289a1134a26044c13062689831202240020000), c328t⟩
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tl.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tr.values = true := by
  decide +kernel
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 2) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590558013001) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 9717505207
noncomputable def c329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc0f00c80f200f830100340c00003c000004c0d
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c329t⟩
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  decide +kernel
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 10997505207
noncomputable def c330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33303c03203c803e00043010003c000300c0d
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c330t⟩
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  decide +kernel
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 12277505207
noncomputable def c331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f30cc00f00f803203c803300340010c07c000000c000300c0d
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c331t⟩
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  decide +kernel
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 14837505207
noncomputable def c332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3330fc03203c803e00043010003c000300c0d
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c332t⟩
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  decide +kernel
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 16117505207
noncomputable def c333tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x88058988a4f5302262aa3d4c1898aa8f5300000293d4400002a8f510000000004008938000100624e00004008988a4f530
noncomputable def c333tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18988002649011347aa9162c4d1eaa4522620009924044c9eaa45000147a8804044800291d8b12000a4762c4c9eaa45
noncomputable def c333tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77505025) c333tll c333tlr
noncomputable def c333trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x13163d547a600080149e9931600527a60008f551e98002000048a626327a9944898d1ea651626347a9945316000048a
noncomputable def c333trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22c4bd548bf0112014a2fe2c480528bf0112f5522fc04480003834c58293d2a80022a8f4aa4c58aa3d2aa2c48000383
noncomputable def c333tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 547681450) c333trl c333trr
noncomputable def c333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590769727057) c333tl c333tr
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x7aa801495478a4fa3d527a80010000), (unpackWindows 7 3 5 0xc4c4898a62c8b1202240020000), c333t⟩
theorem c333tll_closed : every (GhostNGram.checkLocal c333M c333S 2) c333tll.values = true := by
  decide +kernel
theorem c333tlr_closed : every (GhostNGram.checkLocal c333M c333S 2) c333tlr.values = true := by
  decide +kernel
theorem c333tl_closed : every (GhostNGram.checkLocal c333M c333S 2) c333tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77505025) c333tll c333tlr (by decide +kernel) c333tll_closed c333tlr_closed
theorem c333trl_closed : every (GhostNGram.checkLocal c333M c333S 2) c333trl.values = true := by
  decide +kernel
theorem c333trr_closed : every (GhostNGram.checkLocal c333M c333S 2) c333trr.values = true := by
  decide +kernel
theorem c333tr_closed : every (GhostNGram.checkLocal c333M c333S 2) c333tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 547681450) c333trl c333trr (by decide +kernel) c333trl_closed c333trr_closed
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 2) c333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590769727057) c333tl c333tr (by decide +kernel) c333tl_closed c333tr_closed
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 23797505207
noncomputable def c334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc830130343c00003c000300001
noncomputable def c334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fc3fe0fc803e03f8c33
noncomputable def c334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c334tl c334tr
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c334t⟩
theorem c334tl_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tl.values = true := by
  decide +kernel
theorem c334tr_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tr.values = true := by
  decide +kernel
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c334tl c334tr (by decide +kernel) c334tl_closed c334tr_closed
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 760705207
noncomputable def c335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03200f80c10003c000004c0d
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c335t⟩
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  decide +kernel
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 2043905207
noncomputable def c336tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x32300c8300d3c007f001cc03400010c007c00000000c0003c0033001
noncomputable def c336tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00ffc03f3033f00f830330c03ff0f2000fb30f2003c830f23c3c8c03e
noncomputable def c336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c336tl c336tr
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c336t⟩
theorem c336tl_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tl.values = true := by
  decide +kernel
theorem c336tr_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tr.values = true := by
  decide +kernel
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 2) c336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c336tl c336tr (by decide +kernel) c336tl_closed c336tr_closed
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 3323905207
noncomputable def c337tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f2303cb0032cc0340032003c8c001f0004000100000f000c0004300d
noncomputable def c337tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00ffc03c300ff00f83033cc03c003ec00f8f0f20c3cb30f2fc3c8c03e
noncomputable def c337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c337tl c337tr
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c337t⟩
theorem c337tl_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tl.values = true := by
  decide +kernel
theorem c337tr_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tr.values = true := by
  decide +kernel
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 2) c337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c337tl c337tr (by decide +kernel) c337tl_closed c337tr_closed
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 4603905207
noncomputable def c338tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cbc0d00cb0010003c000004c0d
noncomputable def c338tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf8ff2ffc83f2c3c8cf2f3cb3f2
noncomputable def c338tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c338tll c338tlr
noncomputable def c338trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffbcfe0ffb0fe30fbc3e03f8cfe
noncomputable def c338trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc0ffff8c33303cccf
noncomputable def c338tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c338trl c338trr
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c338t⟩
theorem c338tll_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tll.values = true := by
  decide +kernel
theorem c338tlr_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tlr.values = true := by
  decide +kernel
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c338tll c338tlr (by decide +kernel) c338tll_closed c338tlr_closed
theorem c338trl_closed : every (GhostNGram.checkLocal c338M c338S 1) c338trl.values = true := by
  decide +kernel
theorem c338trr_closed : every (GhostNGram.checkLocal c338M c338S 1) c338trr.values = true := by
  decide +kernel
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c338trl c338trr (by decide +kernel) c338trl_closed c338trr_closed
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 5883905207
noncomputable def c339tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8c323037c0d00cb0010037c000000c00000700d
noncomputable def c339tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e30f8ff2ffc803ef3c83f203cb0f233cb3f2
noncomputable def c339tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c339tll c339tlr
noncomputable def c339trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc33fff8033c0cc3fecff8cfe03fb0fef3f8ffe
noncomputable def c339trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fccf0f3f3cf033f0cfc03cc0ff03cccf
noncomputable def c339tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c339trl c339trr
noncomputable def c339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c339tl c339tr
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c339t⟩
theorem c339tll_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tll.values = true := by
  decide +kernel
theorem c339tlr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tlr.values = true := by
  decide +kernel
theorem c339tl_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c339tll c339tlr (by decide +kernel) c339tll_closed c339tlr_closed
theorem c339trl_closed : every (GhostNGram.checkLocal c339M c339S 1) c339trl.values = true := by
  decide +kernel
theorem c339trr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339trr.values = true := by
  decide +kernel
theorem c339tr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c339trl c339trr (by decide +kernel) c339trl_closed c339trr_closed
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c339tl c339tr (by decide +kernel) c339tl_closed c339tr_closed
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 9723905207
noncomputable def c340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f200f8c330034c0d0003c000004032
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c340t⟩
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  decide +kernel
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 12283905207
noncomputable def c341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303c03303c803e30cc00d3037c000000c000004032
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c341t⟩
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  decide +kernel
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 14843905207
noncomputable def c342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03c803e30ccc0d0003c000004032
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c342t⟩
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  decide +kernel
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 16123905207
noncomputable def c343tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0320c037300d000c8f00100000f00000007f001
noncomputable def c343tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0ff30330c0ffc03e3c3cbf0f2000f83033
noncomputable def c343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c343tl c343tr
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcfcc3f00), c343t⟩
theorem c343tl_closed : every (GhostNGram.checkLocal c343M c343S 2) c343tl.values = true := by
  decide +kernel
theorem c343tr_closed : every (GhostNGram.checkLocal c343M c343S 2) c343tr.values = true := by
  decide +kernel
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 2) c343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c343tl c343tr (by decide +kernel) c343tl_closed c343tr_closed
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 17403905207
noncomputable def c344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30fbc3203c83f23037c0d0003c000004032
noncomputable def c344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcc33f0ccc3f0ff8ffe03f8cfef3fbffe
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c344t⟩
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tl.values = true := by
  decide +kernel
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tr.values = true := by
  decide +kernel
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 18683905207
noncomputable def c345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f80fe0fc803e30fbc0d00c80010003c0030340f2
noncomputable def c345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fcc33f0ccffef3f83fefff8c3f
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c345t⟩
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tl.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tr.values = true := by
  decide +kernel
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 767105227
noncomputable def c346tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0010c03730010000430013c004300c3c033c00000000c0003c003f00c
noncomputable def c346tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f3fc3cc30f3cc0cc00f3cc3ccc03ef00fbc032000c8c032000f83033
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c346t⟩
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 2) c346tl.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 2) c346tr.values = true := by
  decide +kernel
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 2) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 767105247
noncomputable def c347tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3300d000cbc001c0004c0010c034f00cfc030300c00000f000cc0300001
noncomputable def c347tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f3fc3cc30f3303cfc0f3cc3cc3033003ccc03e000fb003ef00fb00f3
noncomputable def c347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c347tl c347tr
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c347t⟩
theorem c347tl_closed : every (GhostNGram.checkLocal c347M c347S 2) c347tl.values = true := by
  decide +kernel
theorem c347tr_closed : every (GhostNGram.checkLocal c347M c347S 2) c347tr.values = true := by
  decide +kernel
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 2) c347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c347tl c347tr (by decide +kernel) c347tl_closed c347tr_closed
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 767105267
noncomputable def c348tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c8300dcc03400323c033f00c00000f0000c0300001
noncomputable def c348tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3cc30f3cc3ccf0f30c0cf3033000f8c03ef00f800f3
noncomputable def c348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c348tl c348tr
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c348t⟩
theorem c348tl_closed : every (GhostNGram.checkLocal c348M c348S 2) c348tl.values = true := by
  decide +kernel
theorem c348tr_closed : every (GhostNGram.checkLocal c348M c348S 2) c348tr.values = true := by
  decide +kernel
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 2) c348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c348tl c348tr (by decide +kernel) c348tl_closed c348tr_closed
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 767105327
noncomputable def c349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc03200f8c3330300010003c000030c0d
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c349t⟩
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  decide +kernel
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 767105347
noncomputable def c350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc03200f8c33000400d0003c003030c0d
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c350t⟩
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  decide +kernel
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 767105367
noncomputable def c351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300c803e30cc0010003c003030c0d
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c351t⟩
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  decide +kernel
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 767105427
noncomputable def c352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300c803e30cc0010003c0030f0c0d
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c352t⟩
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  decide +kernel
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 767105447
noncomputable def c353tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300d3c007f0010c037f03c00000f0000c0f00001
noncomputable def c353tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cc00f33c3cc3033f00c8003ef00fb3033
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcfcc3f00), c353t⟩
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 2) c353tl.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 2) c353tr.values = true := by
  decide +kernel
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 2) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 767105547
noncomputable def c354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3034f3cfcf0001f300c3c0003c00fc03c3c
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ccc333ccc0f30cc803e0334ccd00c833e
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c354t⟩
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tl.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 767105567
noncomputable def c355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f30ff803e03f8c333034ffc0004c3c0003c0033f0032
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c355t⟩
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  decide +kernel
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 8386313207
noncomputable def c356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf00c8c330004000f000c0d
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c356t⟩
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  decide +kernel
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 10946313207
noncomputable def c357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf00c8c330004000f000c0d
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c357t⟩
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  decide +kernel
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 21186313247
noncomputable def c358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f30cc03f03c8c0d00c80330c040cc0007c000000c00030000d
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c358t⟩
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  decide +kernel
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 21186313447
noncomputable def c359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3f00c80f230cc0010c040c00003c0003f0c0d
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c359t⟩
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  decide +kernel
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 21186313567
noncomputable def c360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fcc3303c83f200fcc0d000430103f0000f0000c00ff0032
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c360t⟩
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  decide +kernel
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 22469513207
noncomputable def c361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00c800e30cc0c10003c000004c0d
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c361t⟩
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  decide +kernel
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 22472713207
noncomputable def c362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00c800e30cc0c10003c000004c0d
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c362t⟩
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  decide +kernel
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 22475913207
noncomputable def c363t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00c800e30cc0c10003c000004c0d
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c363t⟩
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  decide +kernel
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 22479113207
noncomputable def c364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc03f00c800e00cc0c10037c000000c000004c0d
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c364t⟩
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  decide +kernel
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 22485513207
noncomputable def c365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00c800e30cc0c10003c000004c0d
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c365t⟩
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  decide +kernel
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 22488713207
noncomputable def c366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00c800e30cc0c10003c000004c0d
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c366t⟩
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  decide +kernel
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 22491913207
noncomputable def c367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00c800e30cc0c10003c000004c0d
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c367t⟩
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  decide +kernel
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 22501513207
noncomputable def c368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc03f00c803e00cc0c10037c000000c000004c0d
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c368t⟩
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  decide +kernel
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 22504713207
noncomputable def c369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcc3300fc03e00cb032c0f8cc103070c1c004000f0000013004c0d
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c369t⟩
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  decide +kernel
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 22507913207
noncomputable def c370tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x108430740005610c1d000000088040000b156110112000b074003c210860000f58421837358000100000000004008938000100001e2c56160003e2b0860
noncomputable def c370tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x18ad9ecc0cd8058acf00015860e0d9b9800058b00080162a9c0cd80029e201120000e0c002000048a00018ac30f40060b15b6d001801637580004218383
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1767781706797) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x16058ae2b0ac2108400010000), (unpackWindows 6 3 5 0xcdb373001802240020000), c370t⟩
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tl.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tr.values = true := by
  decide +kernel
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 2) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1767781706797) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 22511113207
noncomputable def c371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00c803e30cc0c10003c000004c0d
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c371t⟩
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  decide +kernel
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 22517513207
noncomputable def c372tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30033003cc003c000000030003c000fc00
noncomputable def c372tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf034300d0303400c13c300000100c04000d
noncomputable def c372tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12480) c372tll c372tlr
noncomputable def c372trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc003e030f80c320cc3400cd000c800f2
noncomputable def c372trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fc303f030fc3333030cc3c3300ccc003f
noncomputable def c372tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c372trl c372trr
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 2 3 2 0xc0), c372t⟩
theorem c372tll_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tll.values = true := by
  decide +kernel
theorem c372tlr_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tlr.values = true := by
  decide +kernel
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12480) c372tll c372tlr (by decide +kernel) c372tll_closed c372tlr_closed
theorem c372trl_closed : every (GhostNGram.checkLocal c372M c372S 2) c372trl.values = true := by
  decide +kernel
theorem c372trr_closed : every (GhostNGram.checkLocal c372M c372S 2) c372trr.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c372trl c372trr (by decide +kernel) c372trl_closed c372trr_closed
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 2) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 23768713207
noncomputable def c373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30fc0f20338c330c04c0d0003c000004032
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c373t⟩
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  decide +kernel
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 23797513207
noncomputable def c374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fcc3303f83fe00fc0f230340320004000f0003c00c043f2
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c374t⟩
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  decide +kernel
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 25026313247
noncomputable def c375tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3300d000cbc001c0004c0010c034f00cfc030300c00000f000cc0300001
noncomputable def c375tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03ff00fc003f3c3cff0f3c00ffc0f30c3cf00f30c0cc00f3303cf30f3
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c375t⟩
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tl.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tr.values = true := by
  decide +kernel
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 2) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 25026313267
noncomputable def c376tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c8300dcc03400323c033f00c00000f0000c0300001
noncomputable def c376tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00fff0f3000fcc03f0c3cf30f30c0cf3033003ccf0f3
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c376t⟩
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tl.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tr.values = true := by
  decide +kernel
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 2) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 25026313447
noncomputable def c377tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300d3c007f0010c037f03c00000f0000c0f00001
noncomputable def c377tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00fff0f3000fc00f3f00c83033cc0ccf0f3
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcfcc3f00), c377t⟩
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 2) c377tl.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 2) c377tr.values = true := by
  decide +kernel
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 2) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 706369227
noncomputable def c378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccc3d00c80cc0003c000030001
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c378t⟩
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  decide +kernel
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 1986369247
noncomputable def c379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30070cc000700103030c00003000f0000cc
noncomputable def c379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c3c8c3330f4032cc04f0100f7032
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c379t⟩
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tl.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tr.values = true := by
  decide +kernel
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 3266369247
noncomputable def c380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x301c330001c0070c00003c0003000cc
noncomputable def c380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f0f230cc0323c0403d30f40f2
noncomputable def c380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c380tl c380tr
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c380t⟩
theorem c380tl_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tl.values = true := by
  decide +kernel
theorem c380tr_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tr.values = true := by
  decide +kernel
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c380tl c380tr (by decide +kernel) c380tl_closed c380tr_closed
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 4546369247
noncomputable def c381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x301c330001c0070c00003c0003000cc
noncomputable def c381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03cb0f230cc0323c0403d30f7032
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c381t⟩
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tl.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tr.values = true := by
  decide +kernel
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 5826369247
noncomputable def c382tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0xf6163400028e47000000400009b41e000000028e48545835c3d80a3921516000163400028e47058d70f0000000801c3d82800028de1c0000000000000801828724000000200004349000000080000001000028de34
noncomputable def c382tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x160028e484d4f60a1c00000a32500010d0000028c94d70f60009b416290000008e48541004d70f60000000a0910d70f0000026231235c3c00000988c0000000000021004000000009b41611
noncomputable def c382tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2034926092911300728) c382tll c382tlr
noncomputable def c382trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x1c3d85800026cd420000040a39213549c3d828000000702000004000000342800005800026cd4248d70f8e48544984000478000009b8d01635c0000028cf5858d7000000a33d10d70f8e48544984f60a78000009b8d
noncomputable def c382trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x3d235c0000a33e4c00043400a391c8770f48d0028e4721c010d7000028cf9361635c0000003c2c001634000009c6f3d8287000000240c00043400000090301635c0000003c2cf61634000009c6f
noncomputable def c382tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 968542761454685522) c382trl c382trr
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2034929391615156533) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 4 6 0x28e40000a30a392100009b000002000000), (unpackWindows 18 4 6 0x61635c01635c3d235c00435c35c3d870f61600001635c3d248d70f10d70f3d858d00058d70f48d00010d70f60a3d8287000004000000), c382t⟩
theorem c382tll_closed : every (GhostNGram.checkLocal c382M c382S 3) c382tll.values = true := by
  decide +kernel
theorem c382tlr_closed : every (GhostNGram.checkLocal c382M c382S 3) c382tlr.values = true := by
  decide +kernel
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 3) c382tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2034926092911300728) c382tll c382tlr (by decide +kernel) c382tll_closed c382tlr_closed
theorem c382trl_closed : every (GhostNGram.checkLocal c382M c382S 3) c382trl.values = true := by
  decide +kernel
theorem c382trr_closed : every (GhostNGram.checkLocal c382M c382S 3) c382trr.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 3) c382tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 968542761454685522) c382trl c382trr (by decide +kernel) c382trl_closed c382trr_closed
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 3) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2034929391615156533) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 8386369247
noncomputable def c383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33303c03200f4c3d03c80cc00040c00003c000030301
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c383t⟩
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  decide +kernel
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 9666369247
noncomputable def c384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc0f30f403203c80010c040c00003c00033003d
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c384t⟩
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  decide +kernel
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 12226369247
noncomputable def c385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f30cc00f03c8c3d00c80330c040cc0007c000000c00030003d
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c385t⟩
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  decide +kernel
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 14786369247
noncomputable def c386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc3f30f403203c80010c040c00003c00033003d
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c386t⟩
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  decide +kernel
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 16066369247
noncomputable def c387tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf301000f400013c0040301f030000cc00000f00000303c0cc
noncomputable def c387tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0fc3033cc0cc303ff00c800f20c0f7303d000cbc0f2
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196669) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xfcc3f00), c387t⟩
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tl.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tr.values = true := by
  decide +kernel
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 2) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196669) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 17346369247
noncomputable def c388tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff30000cc033003cc03f30030c03c303f00000000f00000303f0c0
noncomputable def c388tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03df00f4000100c04003d0f330fccc3c333f0cc03333fccc
noncomputable def c388tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c388tll c388tlr
noncomputable def c388trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf032fc0c8f33dfccf4003230cf7c33d3c0f7f03d00cf4333d
noncomputable def c388trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333ffccfff0330c0fff03f3f3cbfcf23c3cbf0f2033c83033
noncomputable def c388tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c388trl c388trr
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c388t⟩
theorem c388tll_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tll.values = true := by
  decide +kernel
theorem c388tlr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tlr.values = true := by
  decide +kernel
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c388tll c388tlr (by decide +kernel) c388tll_closed c388tlr_closed
theorem c388trl_closed : every (GhostNGram.checkLocal c388M c388S 2) c388trl.values = true := by
  decide +kernel
theorem c388trr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388trr.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c388trl c388trr (by decide +kernel) c388trl_closed c388trr_closed
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 2) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part014
