import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part065
noncomputable def c238M : Machine 4 := unpackMachine4 10998245467
noncomputable def c238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc8c32f0c83323cf003100000c030f0331
noncomputable def c238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0cf333c3cfffc833e33cbcf23fc80f3
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c238t⟩
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tl.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tr.values = true := by
  decide +kernel
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 10947069487
noncomputable def c239t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcffc3cc0cf3fc0cc303200cc8f0f3fc03400313c037f03c00003f0000ccf3c032
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c239t⟩
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 2) c239t.values = true := by
  decide +kernel
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 10947077487
noncomputable def c240tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0c8f00dfc037000dc00c4000df0037f33c0ccf3333cfc00000000c0033000fc0f00031
noncomputable def c240tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300cfff3cc00cff33cc0cf3c33ccfcf33c3cfc033fc0cc0033c0ccbc332c00cff0f3
noncomputable def c240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c240tl c240tr
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c240t⟩
theorem c240tl_closed : every (GhostNGram.checkLocal c240M c240S 2) c240tl.values = true := by
  decide +kernel
theorem c240tr_closed : every (GhostNGram.checkLocal c240M c240S 2) c240tr.values = true := by
  decide +kernel
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 2) c240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c240tl c240tr (by decide +kernel) c240tl_closed c240tr_closed
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 10947093487
noncomputable def c241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3037c0d3cf3f3c00c403c30f3f000003c00f303c3c
noncomputable def c241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3033cf33fccc0f33cc8c33fc34c320ccbc33
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c241t⟩
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tl.values = true := by
  decide +kernel
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tr.values = true := by
  decide +kernel
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 10947101487
noncomputable def c242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xd3034f3cfcf0031f300c3c0003c00fc03c3c
noncomputable def c242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ff3303cfcf30cc8f323c37f0d30cbc33
noncomputable def c242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c242tl c242tr
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c242t⟩
theorem c242tl_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tl.values = true := by
  decide +kernel
theorem c242tr_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tr.values = true := by
  decide +kernel
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c242tl c242tr (by decide +kernel) c242tl_closed c242tr_closed
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 10947133487
noncomputable def c243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f4f3cfcf0031f300c3c0003c00fc03c3c
noncomputable def c243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ff3303cfcf30cc8f323cf7f3d30cbc33
noncomputable def c243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c243tl c243tr
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c243t⟩
theorem c243tl_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tl.values = true := by
  decide +kernel
theorem c243tr_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tr.values = true := by
  decide +kernel
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c243tl c243tr (by decide +kernel) c243tl_closed c243tr_closed
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 10947157487
noncomputable def c244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f4f3cfcf0031f300c3c0003c00fc03c3c
noncomputable def c244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ff3303cfcf30cc8f323cf7f3d30cbc33
noncomputable def c244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c244tl c244tr
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c244t⟩
theorem c244tl_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tl.values = true := by
  decide +kernel
theorem c244tr_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tr.values = true := by
  decide +kernel
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c244tl c244tr (by decide +kernel) c244tl_closed c244tr_closed
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 11014253207
noncomputable def c245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c34c323cc4c310cc4c0dcf030c00f0330000030000300031
noncomputable def c245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f3c0cf0c380f3333fcf23fcbf320cc8f3233cbff2
noncomputable def c245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c245tl c245tr
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c245t⟩
theorem c245tl_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tl.values = true := by
  decide +kernel
theorem c245tr_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tr.values = true := by
  decide +kernel
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c245tl c245tr (by decide +kernel) c245tl_closed c245tr_closed
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 11017453207
noncomputable def c246tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x5b720000082d000160016bdb100000000022810013002d95c30001305ad95c30000090016c81db6e500016bc30b6e5002d6bc30001300000bc300000000000100b6e5000000100b6e500000bc30b6e505ad6bc30
noncomputable def c246tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x50000058ab6e4f0000058a000095b2ac85505b7202d6c85505b725ad6c855000000016c38205b725ad787c1000095b2b87c105b72001787c105b72000027c100009001787c105b7202d787c105b720016c855
noncomputable def c246tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 96018808241) c246tll c246tlr
noncomputable def c246trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0xb6e4f02d6b5e2b6e4f5ad6b5e2b6e4f0000b5e2000005b2acada0012f0000b5e2b6e4f0016b5e2002db0016caca002db02d6caca002db02d9592e000006556cb26002db0000b92e002db5ad9592e002db5ad6caca
noncomputable def c246trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x1602d9566f000165ad9566f05b7202d6b63f05b725ad6b63f000095b2ab63f05b720000b63f000090016b63f00000655954830012f5ad955e20000002d87483000000000b61705b720016b63f
noncomputable def c246tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1301422888418) c246trl c246trr
noncomputable def c246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 47631142) c246tl c246tr
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 4 5 0x5ad9502d955b2ac5ad6c02d6c0016c5b2ab5ad6b02d6b0016b0000b00000), (unpackWindows 5 4 5 0x2db0001605b720000900000), c246t⟩
theorem c246tll_closed : every (GhostNGram.checkLocal c246M c246S 3) c246tll.values = true := by
  decide +kernel
theorem c246tlr_closed : every (GhostNGram.checkLocal c246M c246S 3) c246tlr.values = true := by
  decide +kernel
theorem c246tl_closed : every (GhostNGram.checkLocal c246M c246S 3) c246tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 96018808241) c246tll c246tlr (by decide +kernel) c246tll_closed c246tlr_closed
theorem c246trl_closed : every (GhostNGram.checkLocal c246M c246S 3) c246trl.values = true := by
  decide +kernel
theorem c246trr_closed : every (GhostNGram.checkLocal c246M c246S 3) c246trr.values = true := by
  decide +kernel
theorem c246tr_closed : every (GhostNGram.checkLocal c246M c246S 3) c246tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1301422888418) c246trl c246trr (by decide +kernel) c246trl_closed c246trr_closed
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 3) c246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 47631142) c246tl c246tr (by decide +kernel) c246tl_closed c246tr_closed
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 11030253207
noncomputable def c247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0d30c8c313cc4c0dc3033c00003000cc00031
noncomputable def c247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0f3033cccff3cbff20cc8f32fcc830e
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c247t⟩
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tl.values = true := by
  decide +kernel
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tr.values = true := by
  decide +kernel
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 11033453207
noncomputable def c248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0d30c8c313cc4c0dc3033c00003000cc00031
noncomputable def c248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0f3033cccff3cbff20cc8f32fcc830e
noncomputable def c248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c248tl c248tr
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c248t⟩
theorem c248tl_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tl.values = true := by
  decide +kernel
theorem c248tr_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tr.values = true := by
  decide +kernel
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c248tl c248tr (by decide +kernel) c248tl_closed c248tr_closed
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 11036653207
noncomputable def c249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0d00c8c313cc4c0dc3033c00003000cc00031
noncomputable def c249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3c30e03cc0cffccbcf2f0c83323ccbff2
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c249t⟩
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tl.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tr.values = true := by
  decide +kernel
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 11039853207
noncomputable def c250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0d30c8c313cc4c0dc3033c00003000cc00031
noncomputable def c250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3c03303cc0cff3cbff20cc8f32fcc830e
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c250t⟩
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tl.values = true := by
  decide +kernel
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tr.values = true := by
  decide +kernel
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 11046253207
noncomputable def c251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30d3cc4c0d30c4fc000c43310f030c03303300000300003033c0
noncomputable def c251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf333c3cf03cfff20cf80cff3cbf3233c833230cbc323cc8ff2
noncomputable def c251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c251tl c251tr
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c251t⟩
theorem c251tl_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tl.values = true := by
  decide +kernel
theorem c251tr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tr.values = true := by
  decide +kernel
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c251tl c251tr (by decide +kernel) c251tl_closed c251tr_closed
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 11049453207
noncomputable def c252tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330d0c0c833f13c3c7f0f1fc034f031fc0c4c0c000003c000000c43331
noncomputable def c252tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0cf0cf3c00cf3c3f80cf33c33cf33efccfbf03e00cc8f0f20ccf80f3e
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xfcf0c0), c252t⟩
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tl.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tr.values = true := by
  decide +kernel
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 2) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 11052653207
noncomputable def c253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc323cc4c0d3c373c000c73000003000c300c31
noncomputable def c253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf03cc0cf333cff2ffc8cf23ccbf32f3c833e
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c253t⟩
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tl.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tr.values = true := by
  decide +kernel
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 11062253207
noncomputable def c254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0d30c8f3130c433130370c0cf0330000030000300031
noncomputable def c254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f3c0cf0cf80f3333fcf23fcbf320cc8f3233cbff2
noncomputable def c254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c254tl c254tr
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c254t⟩
theorem c254tl_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tl.values = true := by
  decide +kernel
theorem c254tr_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tr.values = true := by
  decide +kernel
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c254tl c254tr (by decide +kernel) c254tl_closed c254tr_closed
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 11071853207
noncomputable def c255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0d30c8c313cc4c0dc3033c00003000cc00031
noncomputable def c255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0f3033cccff3cbff20cc8f32fcc833e
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c255t⟩
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tl.values = true := by
  decide +kernel
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tr.values = true := by
  decide +kernel
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 11014261207
noncomputable def c256tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x90016e91d000095ba3891d0264c5ad6bd384cbb45ad6bd3800000000022814cbb40016bd380264c02d6bd3800000000001004cbb4000001000264c0000bd384cbb402d6bd38
noncomputable def c256tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x4cbb70000058a000000016e382000005ba38382000050000058a0265d02d7abd10265d5ad7abd1001325ad7abb1001320000beb90265d00002bd1001325add1ee1
noncomputable def c256tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1314261543857) c256tll c256tlr
noncomputable def c256trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x4cbb75ad6b5ea0265702d6b5ea4cbb702d6b5ea026575ad6b5ea000095ad6e8ca026570000b5ea0265d02d6ea460265d5ad6ea460000902d6e8ca4cbb70016b5ea
noncomputable def c256trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x265d5ad6b75f001320016b75f0265d02d6b75f001325ad6b75f000000000b717000005add1c27001325ad6e6760000002dc748300000747074830265d0000b75f
noncomputable def c256tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1314261493366) c256trl c256trr
noncomputable def c256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 42180873816622) c256tl c256tr
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 4 5 0x5ba385add15ad6e02d6e0016e5ad6b02d6b0016b0000b00000), (unpackWindows 4 4 5 0x265d001320000900000), c256t⟩
theorem c256tll_closed : every (GhostNGram.checkLocal c256M c256S 3) c256tll.values = true := by
  decide +kernel
theorem c256tlr_closed : every (GhostNGram.checkLocal c256M c256S 3) c256tlr.values = true := by
  decide +kernel
theorem c256tl_closed : every (GhostNGram.checkLocal c256M c256S 3) c256tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1314261543857) c256tll c256tlr (by decide +kernel) c256tll_closed c256tlr_closed
theorem c256trl_closed : every (GhostNGram.checkLocal c256M c256S 3) c256trl.values = true := by
  decide +kernel
theorem c256trr_closed : every (GhostNGram.checkLocal c256M c256S 3) c256trr.values = true := by
  decide +kernel
theorem c256tr_closed : every (GhostNGram.checkLocal c256M c256S 3) c256tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1314261493366) c256trl c256trr (by decide +kernel) c256trl_closed c256trr_closed
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 3) c256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 42180873816622) c256tl c256tr (by decide +kernel) c256tl_closed c256tr_closed
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 11046261207
noncomputable def c257tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc37330d333c4300dcc0340031300c4f0c000000f0003f300c0f1
noncomputable def c257tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf3333c0cf30033cc0cfccccb303ecc0c803320cccb333e
noncomputable def c257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c257tl c257tr
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c257t⟩
theorem c257tl_closed : every (GhostNGram.checkLocal c257M c257S 2) c257tl.values = true := by
  decide +kernel
theorem c257tr_closed : every (GhostNGram.checkLocal c257M c257S 2) c257tr.values = true := by
  decide +kernel
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 2) c257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c257tl c257tr (by decide +kernel) c257tl_closed c257tr_closed
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 11030269207
noncomputable def c258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb0323c37f0df33400d3037c000000c0000c7c0d
noncomputable def c258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcc0cf33cfcf33fcf00ecc38f320ccb332c3c80f3
noncomputable def c258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c258tl c258tr
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c258t⟩
theorem c258tl_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tl.values = true := by
  decide +kernel
theorem c258tr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tr.values = true := by
  decide +kernel
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c258tl c258tr (by decide +kernel) c258tl_closed c258tr_closed
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 11046269207
noncomputable def c259tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3037031003700d3303cc00000c003c00031
noncomputable def c259tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc8032c0c8c32fc34ccd0c3730d3c37ccd
noncomputable def c259tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c259tll c259tlr
noncomputable def c259trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf33e3cfbf3ec3cb03e3ccbf3203c833e
noncomputable def c259trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccfcfccff333cfcf30fcfff3
noncomputable def c259tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c259trl c259trr
noncomputable def c259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c259tl c259tr
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c259t⟩
theorem c259tll_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tll.values = true := by
  decide +kernel
theorem c259tlr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tlr.values = true := by
  decide +kernel
theorem c259tl_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c259tll c259tlr (by decide +kernel) c259tll_closed c259tlr_closed
theorem c259trl_closed : every (GhostNGram.checkLocal c259M c259S 1) c259trl.values = true := by
  decide +kernel
theorem c259trr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259trr.values = true := by
  decide +kernel
theorem c259tr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c259trl c259trr (by decide +kernel) c259trl_closed c259trr_closed
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c259tl c259tr (by decide +kernel) c259tl_closed c259tr_closed
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 11062269207
noncomputable def c260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303230c8ccd3c37f0df334c0df037cc00000cc000c430d
noncomputable def c260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3033c3f333cfcf33fcf03eccf80f2ccc8f32c3c80f3
noncomputable def c260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c260tl c260tr
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c260t⟩
theorem c260tl_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tl.values = true := by
  decide +kernel
theorem c260tr_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tr.values = true := by
  decide +kernel
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c260tl c260tr (by decide +kernel) c260tl_closed c260tr_closed
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 11014277207
noncomputable def c261tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1327e2074004816c81d001275b2074004b1f881dec120000a07b0e80002810000000040130b0007d30ec2c001f4c00000002281
noncomputable def c261tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x130e801283dec3a05b20f530e9d6c83dec3a75b20f7b0e800782d4c3a00020b7b0e800082d4c3a001e0b530e816c83d
noncomputable def c261tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1310689309) c261tlll c261tllr
noncomputable def c261tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x874a0000e0809800faad9876003eab660928000382ec3b27e20f530ee1f883d4c3ac7e20f7b0eb1f883d4c3b27e20f7b0ee1f883d
noncomputable def c261tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3b0e80127c24c3a75b1f0bb0e9d6c7c24c3a0049f0a1d800ecb260000c7e0e0800061f8382000a00016280049d6c7c2
noncomputable def c261tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1491842) c261tlrl c261tlrr
noncomputable def c261tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4058341517373) c261tll c261tlr
noncomputable def c261trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xec2a001d7a930ee1f87c2ec3b87e1f0930a80075ea4c3b27e1f0bb0ec9f87c24c3ac7e1f0bb0eb1f87c2001327e1f08004e1f87c2
noncomputable def c261trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x21d8000091f4c3a001d85fb0e80076170000002d85c0003f07483876003b2dda1d800004830000b61d20fb048007617
noncomputable def c261trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40803158902) c261trll c261trlr
noncomputable def c261trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8760b63fb8c09800eb657876003ad95c0982d8fee3026003aface1d800ebeb30000fc3f09c098000beb38760002face1d80000ecb
noncomputable def c261trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x21d83f0fc770260093f1de1d8024fc770260fc3f1dc0982d8fc778760093fb8c0983f0fee38760fc3fb8e1d82d8fc77
noncomputable def c261trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40804613859) c261trrl c261trrr
noncomputable def c261tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 47774759) c261trl c261trr
noncomputable def c261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1260357570) c261tl c261tr
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x61f893f0c7e00093f0f049eb63ceb6016c01d6002c0038000), (unpackWindows 7 3 5 0x1d87530ec3b00261d8240048000), c261t⟩
theorem c261tlll_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tlll.values = true := by
  decide +kernel
theorem c261tllr_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tllr.values = true := by
  decide +kernel
theorem c261tll_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1310689309) c261tlll c261tllr (by decide +kernel) c261tlll_closed c261tllr_closed
theorem c261tlrl_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tlrl.values = true := by
  decide +kernel
theorem c261tlrr_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tlrr.values = true := by
  decide +kernel
theorem c261tlr_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1491842) c261tlrl c261tlrr (by decide +kernel) c261tlrl_closed c261tlrr_closed
theorem c261tl_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4058341517373) c261tll c261tlr (by decide +kernel) c261tll_closed c261tlr_closed
theorem c261trll_closed : every (GhostNGram.checkLocal c261M c261S 2) c261trll.values = true := by
  decide +kernel
theorem c261trlr_closed : every (GhostNGram.checkLocal c261M c261S 2) c261trlr.values = true := by
  decide +kernel
theorem c261trl_closed : every (GhostNGram.checkLocal c261M c261S 2) c261trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40803158902) c261trll c261trlr (by decide +kernel) c261trll_closed c261trlr_closed
theorem c261trrl_closed : every (GhostNGram.checkLocal c261M c261S 2) c261trrl.values = true := by
  decide +kernel
theorem c261trrr_closed : every (GhostNGram.checkLocal c261M c261S 2) c261trrr.values = true := by
  decide +kernel
theorem c261trr_closed : every (GhostNGram.checkLocal c261M c261S 2) c261trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40804613859) c261trrl c261trrr (by decide +kernel) c261trrl_closed c261trrr_closed
theorem c261tr_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 47774759) c261trl c261trr (by decide +kernel) c261trl_closed c261trr_closed
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 2) c261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1260357570) c261tl c261tr (by decide +kernel) c261tl_closed c261tr_closed
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 11046277207
noncomputable def c262tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c34300dcc034030d000c700310000030c0cc3033031
noncomputable def c262tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cc8f03200ccb03323cc37f30df0c34330dccc343032
noncomputable def c262tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c262tll c262tlr
noncomputable def c262trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cf00f3303cfc0f3f0cf8c03300cfb033e30cf800f3
noncomputable def c262trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33c00cfc033c30cfcf3ccfcf3333cfccf30f3cffcf3
noncomputable def c262tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199923) c262trl c262trr
noncomputable def c262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246578) c262tl c262tr
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c262t⟩
theorem c262tll_closed : every (GhostNGram.checkLocal c262M c262S 2) c262tll.values = true := by
  decide +kernel
theorem c262tlr_closed : every (GhostNGram.checkLocal c262M c262S 2) c262tlr.values = true := by
  decide +kernel
theorem c262tl_closed : every (GhostNGram.checkLocal c262M c262S 2) c262tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c262tll c262tlr (by decide +kernel) c262tll_closed c262tlr_closed
theorem c262trl_closed : every (GhostNGram.checkLocal c262M c262S 2) c262trl.values = true := by
  decide +kernel
theorem c262trr_closed : every (GhostNGram.checkLocal c262M c262S 2) c262trr.values = true := by
  decide +kernel
theorem c262tr_closed : every (GhostNGram.checkLocal c262M c262S 2) c262tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199923) c262trl c262trr (by decide +kernel) c262trl_closed c262trr_closed
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 2) c262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246578) c262tl c262tr (by decide +kernel) c262tl_closed c262tr_closed
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 11062277207
noncomputable def c263tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2cda3b30b6d924a0000e0a96680eea654cb600024b656680eea650264ecc2db400000022816d360002475b4d9dd98480000000040132d9dd9848dc920000a04004816e91d
noncomputable def c263tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4cac7765b0db4b1dd96c30000002dc5ecda0007dbb0264002f6ee9b900004830000b71d20e9b900eeca6000a000162a5b900eeca696e4000120f7248007717
noncomputable def c263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1500034) c263tl c263tr
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xeec816e01dc002c0038000), (unpackWindows 13 3 5 0x369b4cb6da5932b59b4a6e52dc809952cd959bb9240048000), c263t⟩
theorem c263tl_closed : every (GhostNGram.checkLocal c263M c263S 2) c263tl.values = true := by
  decide +kernel
theorem c263tr_closed : every (GhostNGram.checkLocal c263M c263S 2) c263tr.values = true := by
  decide +kernel
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 2) c263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1500034) c263tl c263tr (by decide +kernel) c263tl_closed c263tr_closed
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 11011093247
noncomputable def c264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf3fc8f3233c80f330c8c0d3c34031000000c0cc4332
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c264t⟩
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  decide +kernel
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 11011133207
noncomputable def c265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0cf30c83323cc803130f7f000003c00f300f3d
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c265t⟩
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  decide +kernel
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 11046341207
noncomputable def c266tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf4f33dfc3c4f03dfc0f40031fc0c4f0c000003f000fc300f0f1
noncomputable def c266tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cffc33ff33e033cc00cffc0f8333e0c0cbf03200cc8f33e
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258877) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c266t⟩
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tl.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tr.values = true := by
  decide +kernel
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 2) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258877) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 11014349207
noncomputable def c267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3323cc8f3d30cbc3200c433100000c00f00c3d
noncomputable def c267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0cf333c3cfffc830e33cbcf23fc80f3
noncomputable def c267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c267tl c267tr
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c267t⟩
theorem c267tl_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tl.values = true := by
  decide +kernel
theorem c267tr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tr.values = true := by
  decide +kernel
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c267tl c267tr (by decide +kernel) c267tl_closed c267tr_closed
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 11030349207
noncomputable def c268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c0cf333c30ef3cbff203ccf32f0c83323cf400000c4c3d30cbf32
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c268t⟩
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  decide +kernel
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 11046349207
noncomputable def c269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3323cc8f3d30cbc3200c4c3d0000cc03f0033d
noncomputable def c269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0cf333c3cfffc833e33cbcf23fc80f3
noncomputable def c269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c269tl c269tr
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c269t⟩
theorem c269tl_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tl.values = true := by
  decide +kernel
theorem c269tr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tr.values = true := by
  decide +kernel
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c269tl c269tr (by decide +kernel) c269tl_closed c269tr_closed
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 11062349207
noncomputable def c270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc8c32f0c83320cc4c3d00000c000c4f3d
noncomputable def c270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0cf333c3cfffc833e33cbcf23fc80f3
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c270t⟩
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tl.values = true := by
  decide +kernel
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tr.values = true := by
  decide +kernel
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 11014357207
noncomputable def c271tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf331fc0c43331000c4cfc0f3f00f031f0f0003c030f00c0c000003c000f03000fc0
noncomputable def c271tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f200cc80f320c0cbf3fdffff7f0320fcf7f03d0ccf4ff3103cc43f31ffcc7f0fd
noncomputable def c271tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258865) c271tll c271tlr
noncomputable def c271trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff0e0fc38ff0efcc38330e3cc380f0e3c038fff2fffcbf3f20cfc8f3f20ffcbf00e
noncomputable def c271trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffcf0ff3cffcffcf3c33cf3cf3c0fcf3c33ff00f0033cf3f33c3cc0cf33ffcff0cf
noncomputable def c271tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c271trl c271trr
noncomputable def c271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c271tl c271tr
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xfcf0c0), c271t⟩
theorem c271tll_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tll.values = true := by
  decide +kernel
theorem c271tlr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tlr.values = true := by
  decide +kernel
theorem c271tl_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258865) c271tll c271tlr (by decide +kernel) c271tll_closed c271tlr_closed
theorem c271trl_closed : every (GhostNGram.checkLocal c271M c271S 2) c271trl.values = true := by
  decide +kernel
theorem c271trr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271trr.values = true := by
  decide +kernel
theorem c271tr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c271trl c271trr (by decide +kernel) c271trl_closed c271trr_closed
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 2) c271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c271tl c271tr (by decide +kernel) c271tl_closed c271tr_closed
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 11046357207
noncomputable def c272tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3032fc0c8333d3ccf7f33d000c7f03100000f0c0fc303f03d
noncomputable def c272tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33c0cf30033cf0cffc0ccf0f30ccf8f33efccfbf0f3
noncomputable def c272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c272tl c272tr
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c272t⟩
theorem c272tl_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tl.values = true := by
  decide +kernel
theorem c272tr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tr.values = true := by
  decide +kernel
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 2) c272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c272tl c272tr (by decide +kernel) c272tl_closed c272tr_closed
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 11011173427
noncomputable def c273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3cc80f330c8c3d3cf433203f0c3c3cf3f000003c00f300031
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c273t⟩
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  decide +kernel
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 11078245207
noncomputable def c274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c83323cc4c310cc4c32cf030c00f0330000030000300031
noncomputable def c274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f3c0cf3c380f3333fff2303bcf2fcc8cf23fc830e
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c274t⟩
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tl.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tr.values = true := by
  decide +kernel
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 11081445207
noncomputable def c275tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33320c0cb303200cc8c0f1000000031300c4ccf1
noncomputable def c275tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3333cc0cf0333c0cf3cc038330eccc3800cf
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c275t⟩
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tl.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tr.values = true := by
  decide +kernel
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 2) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 11094245447
noncomputable def c276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3230cbc320cc8c31000003c00c4f31
noncomputable def c276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf03cc0cf333c30ef3cbff23038f0e
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c276t⟩
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tl.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tr.values = true := by
  decide +kernel
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 11094245487
noncomputable def c277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf20cc8f32fcc8c32000003c00c7c32
noncomputable def c277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf03cc0cf333cc33303830e3c38f33
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c277t⟩
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tl.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tr.values = true := by
  decide +kernel
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 11110253207
noncomputable def c278tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc003030c033033000003000f003f00
noncomputable def c278tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30343313cc4031cf00fc0ff00c31
noncomputable def c278tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 960) c278tll c278tlr
noncomputable def c278trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2fcc8cf2f3c83323c34c32f0c8f32
noncomputable def c278trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3c0f330f833e3cf80cf
noncomputable def c278tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c278trl c278trr
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c278t⟩
theorem c278tll_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tll.values = true := by
  decide +kernel
theorem c278tlr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tlr.values = true := by
  decide +kernel
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 960) c278tll c278tlr (by decide +kernel) c278tll_closed c278tlr_closed
theorem c278trl_closed : every (GhostNGram.checkLocal c278M c278S 1) c278trl.values = true := by
  decide +kernel
theorem c278trr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278trr.values = true := by
  decide +kernel
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c278trl c278trr (by decide +kernel) c278trl_closed c278trr_closed
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 11110261207
noncomputable def c279tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc37330d333c4300dcc0340031300c4f0c000000f0003f300c0f1
noncomputable def c279tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333ccccf033cc00cf3033f303e0ccf83332cc0c80332ccccb333e
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c279t⟩
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tl.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tr.values = true := by
  decide +kernel
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 2) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 11110277207
noncomputable def c280tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0c803320cc37330d0c0c800310c034f0c000000f0003f303300d
noncomputable def c280tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333ccccf333cc00cf3033cc033303cc333eccccb303ecccf80cf3
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c280t⟩
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tl.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tr.values = true := by
  decide +kernel
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 2) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 11110301207
noncomputable def c281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3cf80f33cc8c320cc8c3e30340310037f000003c00f300f0d
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c281t⟩
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  decide +kernel
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 11110309207
noncomputable def c282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0df3000310034f000000c00f003f00
noncomputable def c282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30f8f3e03ccf3200c8c320cc803e
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c282t⟩
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tl.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tr.values = true := by
  decide +kernel
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 11110317207
noncomputable def c283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c0f3003cc3e0cc8f323cf80323034f0df300000f003f0000c4c32
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c283t⟩
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  decide +kernel
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 11110333207
noncomputable def c284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf30f83323cc8f3e3cf403130f7f000003c00f300c32
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c284t⟩
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  decide +kernel
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 11110341207
noncomputable def c285tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf4f33dfc3c4f03dfc0f40031fc0c4f0c000003f000fc300f0f1
noncomputable def c285tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cffc33ff33e033cc00cffc0f8333e0c0cbf03200cc8f33e
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258877) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c285t⟩
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tl.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 2) c285tr.values = true := by
  decide +kernel
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 2) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258877) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 11110349207
noncomputable def c286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c83323cf4c3d0cf4c32ff03cc03f03f000003c003300031
noncomputable def c286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f3c0cf3cf80f3333fff230fbcf2fcc8cf23fc833e
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c286t⟩
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tl.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tr.values = true := by
  decide +kernel
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 11110357207
noncomputable def c287tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cbf0320ccf4f33dfccf400313c0f4f0c000003f000fc303f03d
noncomputable def c287tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cffc33ff0f3033cc00cffccfbf033fc0f8333e3ccf8f0f3
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c287t⟩
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tl.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tr.values = true := by
  decide +kernel
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 2) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 11110397207
noncomputable def c288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf30f83323cc8f3e3cf403130f7f000003c00f300c32
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c288t⟩
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  decide +kernel
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 11113445207
noncomputable def c289t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc33c00cf3c33ff33e0ccf8f33e033cc03320c0cbf0323c3c40000000c7f031fc3c7f03e
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c289t⟩
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 2) c289t.values = true := by
  decide +kernel
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 11145445207
noncomputable def c290t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf303c00e03ccf0f33c83323cc8331000003130c8ff2
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c290t⟩
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  decide +kernel
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 11174261207
noncomputable def c291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc800d30c80310000c003c00331
noncomputable def c291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f033c0f333c8ff200f8c0f
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c291t⟩
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tl.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tr.values = true := by
  decide +kernel
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 11177453207
noncomputable def c292tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03200ccbf00dfc3c433f10c0cbf0310ccc4003100003c0003c0c4f0f1
noncomputable def c292tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0cf0cf3c00cf033cc330f3c33ff33e03cf8333efc0f80c3e3ccf8f0fe
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xfcf0c0), c292t⟩
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tl.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tr.values = true := by
  decide +kernel
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 2) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 11177533207
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c8f03dfc0f4333100003f000000c433f1
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3c330f0033cf0fe3c3c80c3e03cf80cf3
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xfcf0c0), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 2) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 2) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 2) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 11334245227
noncomputable def c294tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303233cc403f1300c4cf0c000c4c3313003303c0c3f0300c0000030000c3300c30c
noncomputable def c294tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfcf0333cc3cf0033c3cce033ccc0cfcffcb3cf2ccfc83f3200cc83332cc3c830ce
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c294t⟩
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tl.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tr.values = true := by
  decide +kernel
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 2) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 11334245347
noncomputable def c295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cbc323cc4c310cc43f1cf3330cc3303c000000c0c030031
noncomputable def c295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfcf033cfce03ccccf0c38ff2ffc8cf23ccbf32f3c8cce
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c295t⟩
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tl.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tr.values = true := by
  decide +kernel
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 11334245367
noncomputable def c296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3033c3323cc8cce00c43f1000300ccc30c32
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c296t⟩
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  decide +kernel
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 11334245447
noncomputable def c297tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0xd4ff45ad6be4000000000022810174c5ad6be402ea6e02d6be40d4ff402d6be402ea6e5ad6be402ea6e0000be400174c0016be40000ba0017099c0000000000100d4ff400000100000ba5c33099c0174c02d6be40
noncomputable def c297tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x50000058ad4ff70000058a00000001703822ea7f00002bd12ea7f5ad7cbd1000005c330382017535ad7cbb9017530000bfc1000ba5ad7cbb100000cc0e9281000ba02d7cbb1017530017cbb9017535ae19fc1
noncomputable def c297tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1544458881) c297tll c297tlr
noncomputable def c297trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x2ea775ad6b5f2017575ad6b5f20175702d6b5f2017570016b5f22ea7702d6b5f2d4ff702d6b5f22ea7f5ad70a66000055ad70cea000ba02d7064e0000586607d262ea7f00000a2e000ba5ad7064e2ea770000b5f2
noncomputable def c297trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0xba5ad6b85f2ea7f5ad6b85f017530016b85f000ba02d6b85f017535ad6b85f000000000b817000005ae198170000002e07483017530017077e017535ad7077e00000866074832ea7f0000b85f
noncomputable def c297tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3747098496775666) c297trl c297trr
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 21523103014) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 4 5 0x5ae195c3305ad70001705ad6b02d6b0016b0000b8660702e0700000), (unpackWindows 5 4 5 0x2ea7f000ba017530000500000), c297t⟩
theorem c297tll_closed : every (GhostNGram.checkLocal c297M c297S 3) c297tll.values = true := by
  decide +kernel
theorem c297tlr_closed : every (GhostNGram.checkLocal c297M c297S 3) c297tlr.values = true := by
  decide +kernel
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 3) c297tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1544458881) c297tll c297tlr (by decide +kernel) c297tll_closed c297tlr_closed
theorem c297trl_closed : every (GhostNGram.checkLocal c297M c297S 3) c297trl.values = true := by
  decide +kernel
theorem c297trr_closed : every (GhostNGram.checkLocal c297M c297S 3) c297trr.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 3) c297tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3747098496775666) c297trl c297trr (by decide +kernel) c297trl_closed c297trr_closed
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 3) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 21523103014) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 11334245467
noncomputable def c298tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33320fcc83032cc0c8033233cf0003100000c03c30cf003f1
noncomputable def c298tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cf33f3c00cf3033c0ccf0c3383ccecf3cb33f2cffc80cf3
noncomputable def c298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c298tl c298tr
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c298t⟩
theorem c298tl_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tl.values = true := by
  decide +kernel
theorem c298tr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tr.values = true := by
  decide +kernel
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 2) c298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c298tl c298tr (by decide +kernel) c298tl_closed c298tr_closed
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 11334245547
noncomputable def c299tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fccff33c0c0f333c03030c00003000cc003c0
noncomputable def c299tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff130cbcf10fc4ff13cc7f3130c7c310cc4cf1
noncomputable def c299tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c299tll c299tlr
noncomputable def c299trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0efc3bff2f03830e33cbcf20cc8f32fcc8ff2
noncomputable def c299trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcf03cc0cff338fceff38ccf
noncomputable def c299tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c299trl c299trr
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c299t⟩
theorem c299tll_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tll.values = true := by
  decide +kernel
theorem c299tlr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tlr.values = true := by
  decide +kernel
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c299tll c299tlr (by decide +kernel) c299tll_closed c299tlr_closed
theorem c299trl_closed : every (GhostNGram.checkLocal c299M c299S 1) c299trl.values = true := by
  decide +kernel
theorem c299trr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299trr.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c299trl c299trr (by decide +kernel) c299trl_closed c299trr_closed
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 11334245567
noncomputable def c300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80310fc70fc000303cccf33fc
noncomputable def c300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c0f3033ccce3cc8cf23fc8fce
noncomputable def c300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c300tl c300tr
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c300t⟩
theorem c300tl_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tl.values = true := by
  decide +kernel
theorem c300tr_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tr.values = true := by
  decide +kernel
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c300tl c300tr (by decide +kernel) c300tl_closed c300tr_closed
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 11337453207
noncomputable def c301tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303230c34cf0d00fc4c33133cc4c00d000c703c0c3f0300c0000030000c3300c031
noncomputable def c301tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfcf0333cc3cf0033c3cce033ccc0cfcffcb3cf2ccfc83f3200cc83332cc3c830ce
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c301t⟩
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tl.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tr.values = true := by
  decide +kernel
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 2) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 11337493207
noncomputable def c302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3033cf3230c8332333800dc0340310000c000fc730d
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c302t⟩
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  decide +kernel
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 11337533207
noncomputable def c303t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33cc00cf0c338303200cc83cce300f4003100fc730c0000033000cf300c33d
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c303t⟩
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 2) c303t.values = true := by
  decide +kernel
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 11337573207
noncomputable def c304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333dc3f43f1c0f433d3f0003100000c03300331
noncomputable def c304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cfce03cc0cf33c8ff230c83323cc8cce
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c304t⟩
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tl.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tr.values = true := by
  decide +kernel
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 11340645207
noncomputable def c305tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2c6203ce34691a00f38b9016203ce344b1a00f38b90000000040000000022810000c3a4a0631a00f38b9
noncomputable def c305tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8c680001c78000016c382000a000162a8e70000382a46203ce34634880f38d1000abbce3463470000382
noncomputable def c305tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411759352017) c305tll c305tlr
noncomputable def c305trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8d22001e93a3188007a4ea462001e938b47000bbb2016805b1c78002ad87a268d1c0001cb8b188007a4e
noncomputable def c305trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16805de6ee31a00079bba468001e6ee34700079bb2c68002dd780002d874830000002d85cb1a00079bb
noncomputable def c305tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23758076494) c305trl c305trr
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2824477869854) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xbb816c0016b61c0038000), (unpackWindows 12 3 5 0xa46918d0b1a00b48d2348c6318963101631a380028000), c305t⟩
theorem c305tll_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tll.values = true := by
  decide +kernel
theorem c305tlr_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tlr.values = true := by
  decide +kernel
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411759352017) c305tll c305tlr (by decide +kernel) c305tll_closed c305tlr_closed
theorem c305trl_closed : every (GhostNGram.checkLocal c305M c305S 2) c305trl.values = true := by
  decide +kernel
theorem c305trr_closed : every (GhostNGram.checkLocal c305M c305S 2) c305trr.values = true := by
  decide +kernel
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23758076494) c305trl c305trr (by decide +kernel) c305trl_closed c305trr_closed
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 2) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2824477869854) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 11343845207
noncomputable def c306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330f033ccce03cf00f30c833200000310fc4f32
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c306t⟩
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  decide +kernel
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 11350245447
noncomputable def c307tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc313cf3f3c00c7c3c000003c30f033c
noncomputable def c307tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323fc7ff130cbcf13cc7f3133c43f1
noncomputable def c307tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c307tll c307tlr
noncomputable def c307trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcce0c38f0efc3bff23ccbf32f3cbc0e
noncomputable def c307trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3c0cf3f3bfce03ccccf
noncomputable def c307tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c307trl c307trr
noncomputable def c307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c307tl c307tr
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c307t⟩
theorem c307tll_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tll.values = true := by
  decide +kernel
theorem c307tlr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tlr.values = true := by
  decide +kernel
theorem c307tl_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c307tll c307tlr (by decide +kernel) c307tll_closed c307tlr_closed
theorem c307trl_closed : every (GhostNGram.checkLocal c307M c307S 1) c307trl.values = true := by
  decide +kernel
theorem c307trr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307trr.values = true := by
  decide +kernel
theorem c307tr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c307trl c307trr (by decide +kernel) c307trl_closed c307trr_closed
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c307tl c307tr (by decide +kernel) c307tl_closed c307tr_closed
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 11366245327
noncomputable def c308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3033cf3230c833233fbf0c00c4c0c000000cf0303f1
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c308t⟩
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  decide +kernel
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 11366245527
noncomputable def c309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310cc43fc3ff3ffcfcf0cfc00003c0f0f3cfc
noncomputable def c309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cffe03cc0cf33c8ff230c83323cc8cfe
noncomputable def c309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c309tl c309tr
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c309t⟩
theorem c309tl_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tl.values = true := by
  decide +kernel
theorem c309tr_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tr.values = true := by
  decide +kernel
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c309tl c309tr (by decide +kernel) c309tl_closed c309tr_closed
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 11366245567
noncomputable def c310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3033c3323cc8cfe00c43f10003c3cfcf0c32
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c310t⟩
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  decide +kernel
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 11369453207
noncomputable def c311tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c7f0313ccc7f331f3300003100003c000f0300f031
noncomputable def c311tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cbf00d3cc37f30d3cfc7f3f13f3c7fcf100fc4f00d
noncomputable def c311tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c311tll c311tlr
noncomputable def c311trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcfbf33e0fcf8ff3efc0f8333e00ccbf0f2ff3c8f33e
noncomputable def c311trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3cf3c33ff0cf3cf3c0cf3fc3f83cfeff3f800cf
noncomputable def c311tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c311trl c311trr
noncomputable def c311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c311tl c311tr
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 4 3 2 0xfcf0c0), c311t⟩
theorem c311tll_closed : every (GhostNGram.checkLocal c311M c311S 2) c311tll.values = true := by
  decide +kernel
theorem c311tlr_closed : every (GhostNGram.checkLocal c311M c311S 2) c311tlr.values = true := by
  decide +kernel
theorem c311tl_closed : every (GhostNGram.checkLocal c311M c311S 2) c311tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c311tll c311tlr (by decide +kernel) c311tll_closed c311tlr_closed
theorem c311trl_closed : every (GhostNGram.checkLocal c311M c311S 2) c311trl.values = true := by
  decide +kernel
theorem c311trr_closed : every (GhostNGram.checkLocal c311M c311S 2) c311trr.values = true := by
  decide +kernel
theorem c311tr_closed : every (GhostNGram.checkLocal c311M c311S 2) c311tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c311trl c311trr (by decide +kernel) c311trl_closed c311trr_closed
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 2) c311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c311tl c311tr (by decide +kernel) c311tl_closed c311tr_closed
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 11369533207
noncomputable def c312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ccfe03cc332fcf4c323ccbc3d0fc4c3df300000f003f0000c4f3d
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c312t⟩
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  decide +kernel
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 11372645207
noncomputable def c313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff2f0fbcf2fcc8cf23fcbc320cc83f1000003130c8f32
noncomputable def c313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fccf033cccf0f3cffefff8cfe3cfbf3ef3f80f3
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c313t⟩
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tl.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tr.values = true := by
  decide +kernel
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 11654245247
noncomputable def c314tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc038f0320c3cb03f1c03c403f10c0cb03310c0c40331000c4000030000c00cc00c400f1
noncomputable def c314tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0f3c30cf00f3c00cf00c3f030fc033f0f0330c0c0f0300c0c0c03c300ccc03c0c0ccf03
noncomputable def c314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c314tl c314tr
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xccc00), c314t⟩
theorem c314tl_closed : every (GhostNGram.checkLocal c314M c314S 2) c314tl.values = true := by
  decide +kernel
theorem c314tr_closed : every (GhostNGram.checkLocal c314M c314S 2) c314tr.values = true := by
  decide +kernel
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 2) c314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c314tl c314tr (by decide +kernel) c314tl_closed c314tr_closed
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 11654245287
noncomputable def c315tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0cc4303100cc4003100000c000300330031
noncomputable def c315tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33830f20c0383032c03c403f1c0fc4f032
noncomputable def c315tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c315tll c315tlr
noncomputable def c315tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0f3c30cf00f3c00cf00c3f030fc033f0f0330c0c0f0300c0c0c03c300ccc03c0c0ccf03
noncomputable def c315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c315tl c315tr
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xccc00), c315t⟩
theorem c315tll_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tll.values = true := by
  decide +kernel
theorem c315tlr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tlr.values = true := by
  decide +kernel
theorem c315tl_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c315tll c315tlr (by decide +kernel) c315tll_closed c315tlr_closed
theorem c315tr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tr.values = true := by
  decide +kernel
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 2) c315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c315tl c315tr (by decide +kernel) c315tl_closed c315tr_closed
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 11654245367
noncomputable def c316tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33300ccc330c00003000cc033c0
noncomputable def c316tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c83f130c8f3100c4c310cc40f1
noncomputable def c316tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c316tll c316tlr
noncomputable def c316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cccf0f3c30f000c303033ccce3038f0e3fcbf3233cbcf2ffc8fce
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c316t⟩
theorem c316tll_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tll.values = true := by
  decide +kernel
theorem c316tlr_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tlr.values = true := by
  decide +kernel
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c316tll c316tlr (by decide +kernel) c316tll_closed c316tlr_closed
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tr.values = true := by
  decide +kernel
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 11654245447
noncomputable def c317tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03830f2cc3c8303200fc4c3f13c0c8c331cc0c40331000c4000030000c03c0c0c400f1
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3cfcc33c03cf0033c030f30c3c30cf0fc0c030303c0c3c03cc3380c03cf00f3f03
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xcc3300), c317t⟩
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tl.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 2) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 11654245487
noncomputable def c318tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c7303100cc4c331000c4c03100000c000300f03031
noncomputable def c318tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300e0c3cb30f20c03b303200fc4c3f10c0c8f032
noncomputable def c318tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c318tll c318tlr
noncomputable def c318trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0300c0c3303ccc0c3c03cc33b30030300f3c03
noncomputable def c318trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3cf0c33f30cf00f3c00cfcfc0c030f30c3cc0cf
noncomputable def c318tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16131) c318trl c318trr
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xcc3300), c318t⟩
theorem c318tll_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tll.values = true := by
  decide +kernel
theorem c318tlr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tlr.values = true := by
  decide +kernel
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c318tll c318tlr (by decide +kernel) c318tll_closed c318tlr_closed
theorem c318trl_closed : every (GhostNGram.checkLocal c318M c318S 2) c318trl.values = true := by
  decide +kernel
theorem c318trr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318trr.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16131) c318trl c318trr (by decide +kernel) c318trl_closed c318trr_closed
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 2) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part065
