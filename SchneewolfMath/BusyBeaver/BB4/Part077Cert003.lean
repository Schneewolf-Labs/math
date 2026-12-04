import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part077
noncomputable def c246M : Machine 4 := unpackMachine4 21151207
noncomputable def c246tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0c73031030c43f0000000330003c000031
noncomputable def c246tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc433f1ccfc43cf1cfcc430f1cc3c73cf1
noncomputable def c246tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209713) c246tll c246tlr
noncomputable def c246tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f38c3ce03f38ccce003c8c0ce00f380f3200cc8c332300c8300d030343c0d330c8cf32
noncomputable def c246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c246tl c246tr
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c246t⟩
theorem c246tll_closed : every (GhostNGram.checkLocal c246M c246S 2) c246tll.values = true := by
  decide +kernel
theorem c246tlr_closed : every (GhostNGram.checkLocal c246M c246S 2) c246tlr.values = true := by
  decide +kernel
theorem c246tl_closed : every (GhostNGram.checkLocal c246M c246S 2) c246tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209713) c246tll c246tlr (by decide +kernel) c246tll_closed c246tlr_closed
theorem c246tr_closed : every (GhostNGram.checkLocal c246M c246S 2) c246tr.values = true := by
  decide +kernel
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 2) c246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c246tl c246tr (by decide +kernel) c246tl_closed c246tr_closed
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 94751207
noncomputable def c247tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc037300d00cc43331cccc4ccc0000c4c0c00000000c0033033031
noncomputable def c247tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0f330303338ccce00c0c0cf2333c800f2ccc34c032303c8c0ce
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c247t⟩
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tl.values = true := by
  decide +kernel
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tr.values = true := by
  decide +kernel
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 2) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 158751207
noncomputable def c248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c8cf2c0c8ccdf3340f230340f1c3c7031000003130c7c0d
noncomputable def c248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf03fc0c303300fc03cc0f00e0338ff20fcb3f2ffcb0ce
noncomputable def c248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c248tl c248tr
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c248t⟩
theorem c248tl_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tl.values = true := by
  decide +kernel
theorem c248tr_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tr.values = true := by
  decide +kernel
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c248tl c248tr (by decide +kernel) c248tl_closed c248tr_closed
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 222751207
noncomputable def c249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cbc0dc0c8c310000031c0c4c0d
noncomputable def c249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f3033c0f0ce33cbcf20338303
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c249t⟩
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tl.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tr.values = true := by
  decide +kernel
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 1566751207
noncomputable def c250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cb03203cb0f230c4c0d0000031c0c7c0d
noncomputable def c250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc0c0c3c30f303033b0ce0c0cf03
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c250t⟩
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tl.values = true := by
  decide +kernel
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tr.values = true := by
  decide +kernel
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 7966751207
noncomputable def c251t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc003cc0c30003c33033033803030030c00f20c034c0320c0c40000300000031cc0c400ce
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c251t⟩
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 2) c251t.values = true := by
  decide +kernel
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 14366751207
noncomputable def c252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c80f23037c0d00c8c3100340310000c00c0c700d
noncomputable def c252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c300fcf03fc0c0c3c33830333cbcf2033b303
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c252t⟩
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tl.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tr.values = true := by
  decide +kernel
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 20766751207
noncomputable def c253tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cb330d300cb300dcccc4300d0cc340331000c7303103300000000300c0c0333003331
noncomputable def c253tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0cff003f00cfcccc33030c0cc3000ff330300c0c3303033380cf2333c8c0ce3333800c3
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c253t⟩
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 2) c253tl.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 2) c253tr.values = true := by
  decide +kernel
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 2) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 414751227
noncomputable def c254tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf1ccfc73f31cf0c73331cc3c40031cc0c40f00000000300030300c31
noncomputable def c254tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33030fc0cc3ce30338ccce33f38c33233cc8c0320c0343c0d330c800f2
noncomputable def c254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c254tl c254tr
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c254t⟩
theorem c254tl_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tl.values = true := by
  decide +kernel
theorem c254tr_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tr.values = true := by
  decide +kernel
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 2) c254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c254tl c254tr (by decide +kernel) c254tl_closed c254tr_closed
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 414751247
noncomputable def c255tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300d00cc703310c0340031000000c0c330333031
noncomputable def c255tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33303333c8c0ce0cc0cc0f2ccc34c032003c80cf2
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c255t⟩
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tl.values = true := by
  decide +kernel
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tr.values = true := by
  decide +kernel
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 2) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 414751267
noncomputable def c256tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfcc73c31cccc40031000000c00030333031
noncomputable def c256tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0343ff1cffc433f1cc3c43cf1cf3c733f1
noncomputable def c256tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c256tll c256tlr
noncomputable def c256tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0c330303c0c0fce00f38c3ce33f38c0ce33cc800f230cc8c032330c8033203cc8ccce
noncomputable def c256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15373) c256tl c256tr
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c256t⟩
theorem c256tll_closed : every (GhostNGram.checkLocal c256M c256S 2) c256tll.values = true := by
  decide +kernel
theorem c256tlr_closed : every (GhostNGram.checkLocal c256M c256S 2) c256tlr.values = true := by
  decide +kernel
theorem c256tl_closed : every (GhostNGram.checkLocal c256M c256S 2) c256tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c256tll c256tlr (by decide +kernel) c256tll_closed c256tlr_closed
theorem c256tr_closed : every (GhostNGram.checkLocal c256M c256S 2) c256tr.values = true := by
  decide +kernel
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 2) c256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15373) c256tl c256tr (by decide +kernel) c256tl_closed c256tr_closed
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 414751287
noncomputable def c257tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff10c0373cf1cfcc730f1ccfc73031cf0c40c0c000000c00000c73331
noncomputable def c257tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf030fc0c030330f38cfce0cc0c00f230338c332300c8cc3233cc8ccce
noncomputable def c257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15373) c257tl c257tr
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c257t⟩
theorem c257tl_closed : every (GhostNGram.checkLocal c257M c257S 2) c257tl.values = true := by
  decide +kernel
theorem c257tr_closed : every (GhostNGram.checkLocal c257M c257S 2) c257tr.values = true := by
  decide +kernel
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 2) c257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15373) c257tl c257tr (by decide +kernel) c257tl_closed c257tr_closed
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 414751327
noncomputable def c258tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc4300dcc3c73cf1ccfc73c31cccc40031000000c0ccc0c73f31
noncomputable def c258tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33030fc0cccce30f38cfce33cc800f2300c8cc3230cc8c0ce
noncomputable def c258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15373) c258tl c258tr
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c258t⟩
theorem c258tl_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tl.values = true := by
  decide +kernel
theorem c258tr_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tr.values = true := by
  decide +kernel
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 2) c258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15373) c258tl c258tr (by decide +kernel) c258tl_closed c258tr_closed
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 414751347
noncomputable def c259tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc4300dcc3c73cf1ccfc73c31cccc40031000000c0ccc0c73f31
noncomputable def c259tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33030fc0cccce30f38cfce33cc800f2300c8cc3230cc8c0ce
noncomputable def c259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15373) c259tl c259tr
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c259t⟩
theorem c259tl_closed : every (GhostNGram.checkLocal c259M c259S 2) c259tl.values = true := by
  decide +kernel
theorem c259tr_closed : every (GhostNGram.checkLocal c259M c259S 2) c259tr.values = true := by
  decide +kernel
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 2) c259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15373) c259tl c259tr (by decide +kernel) c259tl_closed c259tr_closed
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 414751367
noncomputable def c260tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300dccfc73ff1cc3c73331cfcc73cf10f0c43031cc0c40c0c000000c00000c73c31
noncomputable def c260tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0c3f0333f38ccce30f38030300338cf32003c8cc32000c8c03230cc8c0ce
noncomputable def c260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15373) c260tl c260tr
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c260t⟩
theorem c260tl_closed : every (GhostNGram.checkLocal c260M c260S 2) c260tl.values = true := by
  decide +kernel
theorem c260tr_closed : every (GhostNGram.checkLocal c260M c260S 2) c260tr.values = true := by
  decide +kernel
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 2) c260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15373) c260tl c260tr (by decide +kernel) c260tl_closed c260tr_closed
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 414751387
noncomputable def c261tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc4300dcc3c73cf1ccfc73c31cccc40031000000c0ccc0c73f31
noncomputable def c261tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0c3f0330f38cfce0000c00f230338c332300c8cc3233cc8ccce
noncomputable def c261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15373) c261tl c261tr
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c261t⟩
theorem c261tl_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tl.values = true := by
  decide +kernel
theorem c261tr_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tr.values = true := by
  decide +kernel
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 2) c261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15373) c261tl c261tr (by decide +kernel) c261tl_closed c261tr_closed
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 414751427
noncomputable def c262tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33331000c73031cf0c43f00000000c000cc000c3c
noncomputable def c262tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffc733f10ffc73cf10c3c730f10f3c433f1
noncomputable def c262tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212785) c262tll c262tlr
noncomputable def c262trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf230cc80f3233cc8cc32030343c0d300c80332
noncomputable def c262trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0c330303c0c0fce3333803ce30f38cfce
noncomputable def c262tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c262trl c262trr
noncomputable def c262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c262tl c262tr
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c262t⟩
theorem c262tll_closed : every (GhostNGram.checkLocal c262M c262S 2) c262tll.values = true := by
  decide +kernel
theorem c262tlr_closed : every (GhostNGram.checkLocal c262M c262S 2) c262tlr.values = true := by
  decide +kernel
theorem c262tl_closed : every (GhostNGram.checkLocal c262M c262S 2) c262tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212785) c262tll c262tlr (by decide +kernel) c262tll_closed c262tlr_closed
theorem c262trl_closed : every (GhostNGram.checkLocal c262M c262S 2) c262trl.values = true := by
  decide +kernel
theorem c262trr_closed : every (GhostNGram.checkLocal c262M c262S 2) c262trr.values = true := by
  decide +kernel
theorem c262tr_closed : every (GhostNGram.checkLocal c262M c262S 2) c262tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c262trl c262trr (by decide +kernel) c262trl_closed c262trr_closed
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 2) c262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c262tl c262tr (by decide +kernel) c262tl_closed c262tr_closed
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 414751447
noncomputable def c263tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccfc73ff1cc3c43f31cfcc73cf10ccc73031cf0c40c3c000000c00000c73331
noncomputable def c263tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0c3f0333f38ccce30f38030330338cf32003c8cc320f034c03230cc80cce
noncomputable def c263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c263tl c263tr
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c263t⟩
theorem c263tl_closed : every (GhostNGram.checkLocal c263M c263S 2) c263tl.values = true := by
  decide +kernel
theorem c263tr_closed : every (GhostNGram.checkLocal c263M c263S 2) c263tr.values = true := by
  decide +kernel
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 2) c263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c263tl c263tr (by decide +kernel) c263tl_closed c263tr_closed
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 414751487
noncomputable def c264t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303300c800f23033b3031000000c3c000c4300d
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c264t⟩
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 2) c264t.values = true := by
  decide +kernel
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 414751527
noncomputable def c265tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x109b8a0400380026153b120000a04000000228100010988a0400a66d09a4000f684dcc000016d099c000000004000005a1310001d99b426900005a13750
noncomputable def c265tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x12ade739cd900000114e092ad8005cd94ab602e73652ad9739cd905125b41534ec4e6d054d000f09b9854000426ea1d3b125b41534144e6d054d
noncomputable def c265tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1009133077) c265tll c265tlr
noncomputable def c265trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x28951736dc262559cdb70989500b6dc2a25402db7098951736dc201d80016c980765a134ba00013714e08076000048a01d9684d22800a5a134ba
noncomputable def c265trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x144e73682b000e02da0ccec4973682b05125cda0acec4e73682ba2545ce6db98956739b6e625402e6dba89500b9b6e62545ce6dba8956739b6e
noncomputable def c265tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2788884180418) c265trl c265trr
noncomputable def c265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 79975298) c265tl c265tr
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x339c973901739cd8b9b00b6b4279b40b68426e000b09880010000), (unpackWindows 8 3 5 0x2803b2895312a051276240038000), c265t⟩
theorem c265tll_closed : every (GhostNGram.checkLocal c265M c265S 2) c265tll.values = true := by
  decide +kernel
theorem c265tlr_closed : every (GhostNGram.checkLocal c265M c265S 2) c265tlr.values = true := by
  decide +kernel
theorem c265tl_closed : every (GhostNGram.checkLocal c265M c265S 2) c265tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1009133077) c265tll c265tlr (by decide +kernel) c265tll_closed c265tlr_closed
theorem c265trl_closed : every (GhostNGram.checkLocal c265M c265S 2) c265trl.values = true := by
  decide +kernel
theorem c265trr_closed : every (GhostNGram.checkLocal c265M c265S 2) c265trr.values = true := by
  decide +kernel
theorem c265tr_closed : every (GhostNGram.checkLocal c265M c265S 2) c265tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2788884180418) c265trl c265trr (by decide +kernel) c265trl_closed c265trr_closed
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 2) c265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 79975298) c265tl c265tr (by decide +kernel) c265tl_closed c265tr_closed
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 414751547
noncomputable def c266tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfcc73c31cccc4003100000003c030f33031
noncomputable def c266tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3343c0d0c3373ff1cc3c73cf1ccfc4300d
noncomputable def c266tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c266tll c266tlr
noncomputable def c266trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c38c00e3303800f2330c8c33233cc803f2
noncomputable def c266trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0c3c030cc0ccfce30338ccce30f383003
noncomputable def c266tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53006) c266trl c266trr
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c266t⟩
theorem c266tll_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tll.values = true := by
  decide +kernel
theorem c266tlr_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tlr.values = true := by
  decide +kernel
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c266tll c266tlr (by decide +kernel) c266tll_closed c266tlr_closed
theorem c266trl_closed : every (GhostNGram.checkLocal c266M c266S 2) c266trl.values = true := by
  decide +kernel
theorem c266trr_closed : every (GhostNGram.checkLocal c266M c266S 2) c266trr.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53006) c266trl c266trr (by decide +kernel) c266trl_closed c266trr_closed
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 2) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 414751567
noncomputable def c267tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc4300dcc3c73cf1ccfc73c31cccc40031000000c3ccc0c73f31
noncomputable def c267tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33030fc0cccce30f38cfce33cc800f2300c8cc3230cc8c0ce
noncomputable def c267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15373) c267tl c267tr
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c267t⟩
theorem c267tl_closed : every (GhostNGram.checkLocal c267M c267S 2) c267tl.values = true := by
  decide +kernel
theorem c267tr_closed : every (GhostNGram.checkLocal c267M c267S 2) c267tr.values = true := by
  decide +kernel
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 2) c267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15373) c267tl c267tr (by decide +kernel) c267tl_closed c267tr_closed
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 414751587
noncomputable def c268tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f1cffc730f1cccc73f31cf3c73031030c40c3c000000300000c73c31
noncomputable def c268tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f030030ccfce33338c3ce0cc0ccf32003c8cc320f034c03230cc8c0ce
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c268t⟩
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tl.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tr.values = true := by
  decide +kernel
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 2) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 478751207
noncomputable def c269tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c73331cfcc40c31000000031cc0c73c31
noncomputable def c269tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30373ff10c03733f10f3c73cf10cfc43ff1
noncomputable def c269tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c269tll c269tlr
noncomputable def c269tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0c330303c0c0fce00f38c3ce33f38c0ce33cc800f230cc8c032330c8033203cc8ccce
noncomputable def c269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15373) c269tl c269tr
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c269t⟩
theorem c269tll_closed : every (GhostNGram.checkLocal c269M c269S 2) c269tll.values = true := by
  decide +kernel
theorem c269tlr_closed : every (GhostNGram.checkLocal c269M c269S 2) c269tlr.values = true := by
  decide +kernel
theorem c269tl_closed : every (GhostNGram.checkLocal c269M c269S 2) c269tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c269tll c269tlr (by decide +kernel) c269tll_closed c269tlr_closed
theorem c269tr_closed : every (GhostNGram.checkLocal c269M c269S 2) c269tr.values = true := by
  decide +kernel
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 2) c269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15373) c269tl c269tr (by decide +kernel) c269tl_closed c269tr_closed
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 542751207
noncomputable def c270tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcccc73c310ccc730310000000310c0c43c31
noncomputable def c270tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc8300d0f03733f1cfcc730f1cf3c73ff1
noncomputable def c270tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c270tll c270tlr
noncomputable def c270tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0c03030cc0ccfce33338c3ce0000cc0ce0303800ce33cc80c32330c8c332003c80cce
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c270t⟩
theorem c270tll_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tll.values = true := by
  decide +kernel
theorem c270tlr_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tlr.values = true := by
  decide +kernel
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c270tll c270tlr (by decide +kernel) c270tll_closed c270tlr_closed
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tr.values = true := by
  decide +kernel
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 2) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 8286751207
noncomputable def c271tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0343c0dcf3c733f1cffc73331cfcc73031000000031cf0c730f1
noncomputable def c271tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f030303cc3ce33f383303003c8c0ce330c8c33233cc8ccce
noncomputable def c271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c271tl c271tr
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c271t⟩
theorem c271tl_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tl.values = true := by
  decide +kernel
theorem c271tr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tr.values = true := by
  decide +kernel
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 2) c271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c271tl c271tr (by decide +kernel) c271tl_closed c271tr_closed
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 21086751207
noncomputable def c272tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xeeab14540003aac81d0000eab0a040038002515000eea89454ea4800028100000008a04003c9d56280000000040000049d5100000127559000003aa2281
noncomputable def c272tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x558538201d40001228104de4ed5500000114e0800054453823a92593b554104964ed554eb202def253ac96f7bc94eb37bdef24ea4de4ed55
noncomputable def c272tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1351975197641) c272tll c272tlr
noncomputable def c272trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x149d00b7966827402de59a09d16f2cba52757bcb2ea09d5ef2cba527402cb2ea09d00b2cba01d4001649807549d54b2002127552c949d16f2cba
noncomputable def c272trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xea4def276b04137bc9dac00380b272b3a925bc9dac10496f276b0000593aa7c0755e4eaa782745bde59949d5ef796682757bde5980085e4eaa7
noncomputable def c272tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1416557984102) c272trl c272trr
noncomputable def c272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31484368010) c272tl c272tr
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2f7b96f7016f2756f7916f201657938b273aac000aea880010000), (unpackWindows 8 3 5 0x8274a4e800800ea041275240038000), c272t⟩
theorem c272tll_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tll.values = true := by
  decide +kernel
theorem c272tlr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tlr.values = true := by
  decide +kernel
theorem c272tl_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1351975197641) c272tll c272tlr (by decide +kernel) c272tll_closed c272tlr_closed
theorem c272trl_closed : every (GhostNGram.checkLocal c272M c272S 2) c272trl.values = true := by
  decide +kernel
theorem c272trr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272trr.values = true := by
  decide +kernel
theorem c272tr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1416557984102) c272trl c272trr (by decide +kernel) c272trl_closed c272trr_closed
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 2) c272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31484368010) c272tl c272tr (by decide +kernel) c272tl_closed c272tr_closed
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 734751207
noncomputable def c273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330d3c34c0df03430d00c70310000cc0f300c31
noncomputable def c273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fccf0ce0ccf33333cbcf2c0c80f2c3c80ce
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c273t⟩
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tl.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tr.values = true := by
  decide +kernel
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 8478751207
noncomputable def c274tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff10c034f3f13f3c733f1cffc73c31cfcc40031000000c00cc0c4f0f1
noncomputable def c274tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccc0f0f33f383fce0ccccc0ce33338cf32300c8cc32003c833ce
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15373) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c274t⟩
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tl.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tr.values = true := by
  decide +kernel
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 2) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15373) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 21278751207
noncomputable def c275tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x7572ee9253aa5cbba494003800251500000008a0400072e2281000fcb89456524e797778da8e0000a04ea4e79777800000000400000679710054939e5dde0ea48000281
noncomputable def c275tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4fb600015953ed80055653a925cf3d75524973cf5d94925cf3d74ea4833cf5d54920cf3d740788005cd194a5cbba497db88000cb1f6e20017346524833cf5d
noncomputable def c275tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1454235380005) c275tll c275tlr
noncomputable def c275trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4fb6006791800380b9e463aa59e5d2e952967974ba94a59e5d2ebdb50000616f6d40016878075000048a00000114e080005c4538201d59e5d2280750005a26
noncomputable def c275trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x527c5cf2fbe49f173cbef4fb602d22ad49f033cbef927c0cf2fbc000173cb9f4fb600322ad49f00b9df2527c00677ca49f0019df2927c02e77c800380b48ab
noncomputable def c275tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1369424240198) c275trl c275trr
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4240474899330) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x173c067802e400ce797000bcb880010000), (unpackWindows 13 3 5 0x493e527c9f6e5292a523aa5eda80754a49549275240038000), c275t⟩
theorem c275tll_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tll.values = true := by
  decide +kernel
theorem c275tlr_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tlr.values = true := by
  decide +kernel
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1454235380005) c275tll c275tlr (by decide +kernel) c275tll_closed c275tlr_closed
theorem c275trl_closed : every (GhostNGram.checkLocal c275M c275S 2) c275trl.values = true := by
  decide +kernel
theorem c275trr_closed : every (GhostNGram.checkLocal c275M c275S 2) c275trr.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1369424240198) c275trl c275trr (by decide +kernel) c275trl_closed c275trr_closed
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 2) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4240474899330) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 862751207
noncomputable def c276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cbc0dc0c8c310000031c0c4c0d
noncomputable def c276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3333ccf0ce33cbcf20338333
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c276t⟩
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tl.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tr.values = true := by
  decide +kernel
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 2206751207
noncomputable def c277tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3303c0c00330300c000003c00000300c0c0
noncomputable def c277tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cc4033130cc4f031f33000031cc0c7f031
noncomputable def c277tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52416) c277tlll c277tllr
noncomputable def c277tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc34330dccc34300dcccc4f331fccc7300d
noncomputable def c277tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c8ccf2f33cbc0f2300c800f2303c80cf2
noncomputable def c277tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258829) c277tlrl c277tlrr
noncomputable def c277tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c277tll c277tlr
noncomputable def c277trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc33b30ce3c33bc0ce3f3cbfcf23033830ce
noncomputable def c277trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcccffcce00ccf3cce3333bccce0f338fcce
noncomputable def c277trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c277trll c277trlr
noncomputable def c277trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3cc3cf33f3ccf0f33cccff3330c3cff0f3
noncomputable def c277trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc3f330f3cc3fc30ffc03c030f30c3c330f
noncomputable def c277trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61455) c277trrl c277trrr
noncomputable def c277tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209715) c277trl c277trr
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c277t⟩
theorem c277tlll_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tlll.values = true := by
  decide +kernel
theorem c277tllr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tllr.values = true := by
  decide +kernel
theorem c277tll_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52416) c277tlll c277tllr (by decide +kernel) c277tlll_closed c277tllr_closed
theorem c277tlrl_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tlrl.values = true := by
  decide +kernel
theorem c277tlrr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tlrr.values = true := by
  decide +kernel
theorem c277tlr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258829) c277tlrl c277tlrr (by decide +kernel) c277tlrl_closed c277tlrr_closed
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c277tll c277tlr (by decide +kernel) c277tll_closed c277tlr_closed
theorem c277trll_closed : every (GhostNGram.checkLocal c277M c277S 2) c277trll.values = true := by
  decide +kernel
theorem c277trlr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277trlr.values = true := by
  decide +kernel
theorem c277trl_closed : every (GhostNGram.checkLocal c277M c277S 2) c277trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c277trll c277trlr (by decide +kernel) c277trll_closed c277trlr_closed
theorem c277trrl_closed : every (GhostNGram.checkLocal c277M c277S 2) c277trrl.values = true := by
  decide +kernel
theorem c277trrr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277trrr.values = true := by
  decide +kernel
theorem c277trr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61455) c277trrl c277trrr (by decide +kernel) c277trrl_closed c277trrr_closed
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209715) c277trl c277trr (by decide +kernel) c277trl_closed c277trr_closed
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 2) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 15006751207
noncomputable def c278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cbc0dc0c80f2c0c4c310003c0000c4c0d
noncomputable def c278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fff3333cfcf30ccf333f3c80cec338f33
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c278t⟩
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tl.values = true := by
  decide +kernel
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tr.values = true := by
  decide +kernel
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 1054751227
noncomputable def c279tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303310c0373031000c7003100cc40cccc3330030c0000000c0c0c30cccc
noncomputable def c279tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccf3333c33c8ccf23033b00f2303c8c0320cc37330d003c80cf2
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c279t⟩
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tl.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tr.values = true := by
  decide +kernel
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 2) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 1054751247
noncomputable def c280t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccccc032003c8c0cecc0c4300d000000ccc000c4030d
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c280t⟩
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 2) c280t.values = true := by
  decide +kernel
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 1054751267
noncomputable def c281tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xfe589854003f96e6150001e5b8a0400000022810001e588a04003800261500016f2dd4000a66d1924000f6f2dcc000016d191c000000004000005bcb10001d99b46490ec48000281
noncomputable def c281tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x76000048a01d96f2d2280002c453824f379ce736400000453820000b714e093cd8005cd94f3602e7364ec4e6dee2d3b125b7b8b414496dee2d05139b7b8b53cd9739cd9
noncomputable def c281tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 127330845) c281tll c281tlr
noncomputable def c281trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x189e6739b6ea2799ce6db989e1739b6e627802e6dba89e00b9b6ea2785ce6db81491736f463b259cdbd1800900b6f4601d96f2d2e800a5bcb4ba3b245cdbd181496736f46
noncomputable def c281trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xec4e7368f305139cda3ccec497368f301d99b7972c00a66de5cb05125cda3ce89e6736dfa000e02da2ce89e1736dfaa27802db7e989e1736dfa62799cdb7e800016de5cb
noncomputable def c281tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1691680992762) c281trl c281trr
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31675407142) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x336f16dece725ce405ce7362e6c02dbcb75bcb000be5880010000), (unpackWindows 8 3 5 0xa278c4f000a00ec051276240038000), c281t⟩
theorem c281tll_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tll.values = true := by
  decide +kernel
theorem c281tlr_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tlr.values = true := by
  decide +kernel
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 127330845) c281tll c281tlr (by decide +kernel) c281tll_closed c281tlr_closed
theorem c281trl_closed : every (GhostNGram.checkLocal c281M c281S 2) c281trl.values = true := by
  decide +kernel
theorem c281trr_closed : every (GhostNGram.checkLocal c281M c281S 2) c281trr.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1691680992762) c281trl c281trr (by decide +kernel) c281trl_closed c281trr_closed
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 2) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31675407142) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 1054751327
noncomputable def c282tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f1cffc730f1cccc73f31cf3c73031030c40ccc000000300000c73c31
noncomputable def c282tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccc3f3333338c3ce33f38cf32003c8cc320f034c03230cc8c0ce
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c282t⟩
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tl.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tr.values = true := by
  decide +kernel
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 2) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 1054751347
noncomputable def c283tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc034330d0ccc733310c0340031cc0c40ccc000000cc0333300331
noncomputable def c283tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3333ccccc0cce333380333033c8ccf2300c800f2303c8c0ce
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c283t⟩
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tl.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tr.values = true := by
  decide +kernel
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 2) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 1054751387
noncomputable def c284tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3403310c037300d333300031000000cc0033333031
noncomputable def c284tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333333033803330cccc0cf2300c800f2303c8ccf2
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c284t⟩
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tl.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tr.values = true := by
  decide +kernel
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 2) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 1054751427
noncomputable def c285tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300d333f00031cc0c7333c00000f0c00ccf00cfc
noncomputable def c285tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcccccc0ce0cccc00f20cc37330d300c8c0f2
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c285t⟩
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tl.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tr.values = true := by
  decide +kernel
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 2) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 1054751447
noncomputable def c286t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33333303383333003cb330d300c8c0f2cc03730310c034ccfc000000cfc000c4330d
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c286t⟩
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 2) c286t.values = true := by
  decide +kernel
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 1054751527
noncomputable def c287tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8a040004662281000f88cdcc000062337503b120000a0400a5b119a401d98c4669000016d199c000000004000005a3310001d96c4669000a63119a4
noncomputable def c287tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x144e31154d00000114e08ec4db1154d05136c45534ec4e31154d000119ba874ec496d154d000e0009854003c662615000f19b985414496d154d
noncomputable def c287tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73851521) c287tll c287tlr
noncomputable def c287trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa25402db11989516d8c4601d988cd2e800a62334ba625402db1180760005b2601d968cd2e80765a3348a00013714e08076000048a01d988cd22800a5a334ba
noncomputable def c287trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x144e3188ab000e02da2ccec4db188ab05136c622acec4e3188aba2558c63118ec496d88ab62556c6311a8955b18c4662558c6311814496d88ab
noncomputable def c287tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2788799908934) c287trl c287trr
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 79975298) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x318c5b182db002db119da33c6236c44b68c66e000b19880010000), (unpackWindows 6 3 5 0xa00ec051276240038000), c287t⟩
theorem c287tll_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tll.values = true := by
  decide +kernel
theorem c287tlr_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tlr.values = true := by
  decide +kernel
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73851521) c287tll c287tlr (by decide +kernel) c287tll_closed c287tlr_closed
theorem c287trl_closed : every (GhostNGram.checkLocal c287M c287S 2) c287trl.values = true := by
  decide +kernel
theorem c287trr_closed : every (GhostNGram.checkLocal c287M c287S 2) c287trr.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2788799908934) c287trl c287trr (by decide +kernel) c287trl_closed c287trr_closed
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 2) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 79975298) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 1054751547
noncomputable def c288t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccce0cccc0ff2300c800f23033803f10c0340031000000cfccc0c433cd
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0x3300), c288t⟩
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 2) c288t.values = true := by
  decide +kernel
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 1054751567
noncomputable def c289tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfcc73c31cccc400310000000fc033f33031
noncomputable def c289tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c830cd0f334300dcf3c733f1cffc43c0d
noncomputable def c289tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c289tll c289tlr
noncomputable def c289tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfccc3c330cccccfce33338c3ce0c0cccf0e33038c30e00fc8c33233cc800f230038c0ce
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c289t⟩
theorem c289tll_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tll.values = true := by
  decide +kernel
theorem c289tlr_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tlr.values = true := by
  decide +kernel
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c289tll c289tlr (by decide +kernel) c289tll_closed c289tlr_closed
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tr.values = true := by
  decide +kernel
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 2) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 1054751587
noncomputable def c290tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330f103cc73f31cf0c40031cc0c7333103ff00cfc333f000fc000000fc0303f0cffc
noncomputable def c290tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc032ccf373fcdcc3343f0dcfc373ccd0cc343c0dcf034300dccfc73ff1cc037330d
noncomputable def c290tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c290tll c290tlr
noncomputable def c290trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3ce30338ccce30c38c00e33038cf0e30fc80cf2333c800f230cc8cf32303c8cff2
noncomputable def c290trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffcf3ff3ccfcc03f30cfcc0ff30fccc3333ccccc3c330c0cf3033cf0cf3f33
noncomputable def c290tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53198) c290trl c290trr
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c290t⟩
theorem c290tll_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tll.values = true := by
  decide +kernel
theorem c290tlr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tlr.values = true := by
  decide +kernel
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c290tll c290tlr (by decide +kernel) c290tll_closed c290tlr_closed
theorem c290trl_closed : every (GhostNGram.checkLocal c290M c290S 2) c290trl.values = true := by
  decide +kernel
theorem c290trr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290trr.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53198) c290trl c290trr (by decide +kernel) c290trl_closed c290trr_closed
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 2) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 1118751207
noncomputable def c291tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfc400f1cc3c73cf1cf0c73331000000031cc0c73f31
noncomputable def c291tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3320f334c032330c830cd0c0343c0d003340ccd
noncomputable def c291tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c291tll c291tlr
noncomputable def c291trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c38030e30c380f0e300380c0e003c803f200038cc0e
noncomputable def c291trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33030cc3c330cccc003333338c3ce33f383033
noncomputable def c291tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c291trl c291trr
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c291t⟩
theorem c291tll_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tll.values = true := by
  decide +kernel
theorem c291tlr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tlr.values = true := by
  decide +kernel
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c291tll c291tlr (by decide +kernel) c291tll_closed c291tlr_closed
theorem c291trl_closed : every (GhostNGram.checkLocal c291M c291S 2) c291trl.values = true := by
  decide +kernel
theorem c291trr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291trr.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c291trl c291trr (by decide +kernel) c291trl_closed c291trr_closed
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 2) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 1182751207
noncomputable def c292tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf20cc37330d300c8300d000000031cc0c7300d
noncomputable def c292tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccccc03330cccc0cce033c8ccf230338ccce
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c292t⟩
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tl.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tr.values = true := by
  decide +kernel
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 2) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 8926751207
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff10c0373cf1cfcc730f1ccfc40c31cf0c40031000000300cc0c73331
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccc0ccf30f38cfce0cccc00f230338c332300c8cc3233cc8ccce
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15373) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 2) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 2) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 2) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15373) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part077
