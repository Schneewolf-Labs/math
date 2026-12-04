import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part150
noncomputable def c654M : Machine 4 := unpackMachine4 4988868657
noncomputable def c654tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff0fc3c3fcf0fcfc3f330000c3f030ff0c3ff30
noncomputable def c654tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f13ccc4ff31003c4f0310f0f030fc0f3f0fc31
noncomputable def c654tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12348) c654tll c654tlr
noncomputable def c654trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303e3cf34ffcd000f8f0cd3f034f30d3fc34fccd
noncomputable def c654trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf003cc0cf30033c0f3e0f0f8033e0ccf83f3e
noncomputable def c654tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3134) c654trl c654trr
noncomputable def c654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c654tl c654tr
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c654t⟩
theorem c654tll_closed : every (GhostNGram.checkLocal c654M c654S 2) c654tll.values = true := by
  decide +kernel
theorem c654tlr_closed : every (GhostNGram.checkLocal c654M c654S 2) c654tlr.values = true := by
  decide +kernel
theorem c654tl_closed : every (GhostNGram.checkLocal c654M c654S 2) c654tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12348) c654tll c654tlr (by decide +kernel) c654tll_closed c654tlr_closed
theorem c654trl_closed : every (GhostNGram.checkLocal c654M c654S 2) c654trl.values = true := by
  decide +kernel
theorem c654trr_closed : every (GhostNGram.checkLocal c654M c654S 2) c654trr.values = true := by
  decide +kernel
theorem c654tr_closed : every (GhostNGram.checkLocal c654M c654S 2) c654tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3134) c654trl c654trr (by decide +kernel) c654trl_closed c654trr_closed
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 2) c654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c654tl c654tr (by decide +kernel) c654tl_closed c654tr_closed
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 5116868657
noncomputable def c655tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcfff3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c655tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcd00f8ccdf334fcdffc7c0dfcc40f1f3c7f0d
noncomputable def c655tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c655tll c655tlr
noncomputable def c655trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fe03cc0fec3f83feccf8f3e30fbc3e0cfbf3e
noncomputable def c655trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcfffcc0cff3cc3f33fccccf
noncomputable def c655tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c655trl c655trr
noncomputable def c655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c655tl c655tr
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c655t⟩
theorem c655tll_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tll.values = true := by
  decide +kernel
theorem c655tlr_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tlr.values = true := by
  decide +kernel
theorem c655tl_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c655tll c655tlr (by decide +kernel) c655tll_closed c655tlr_closed
theorem c655trl_closed : every (GhostNGram.checkLocal c655M c655S 1) c655trl.values = true := by
  decide +kernel
theorem c655trr_closed : every (GhostNGram.checkLocal c655M c655S 1) c655trr.values = true := by
  decide +kernel
theorem c655tr_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c655trl c655trr (by decide +kernel) c655trl_closed c655trr_closed
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 1) c655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c655tl c655tr (by decide +kernel) c655tl_closed c655tr_closed
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 5244868657
noncomputable def c656tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf333c3cf3c3cc0f0c3c0cf3ff0f3c03f0fcc0030f0c033003c003c
noncomputable def c656tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f1f3c43f1c3c7f3103c4cf1f0c7ffc30c43fc33f3cfc3ff0f31
noncomputable def c656tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c656tll c656tlr
noncomputable def c656trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf833eccf8c3e00fb03ef0f8fcd3337ccd3c37ff13037c0dfc37fcd
noncomputable def c656trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc33cccfcc3f00f0c3c0cf0f0ccc3f30c0c3000c303c30c00f
noncomputable def c656tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c656trl c656trr
noncomputable def c656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c656tl c656tr
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c656t⟩
theorem c656tll_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tll.values = true := by
  decide +kernel
theorem c656tlr_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tlr.values = true := by
  decide +kernel
theorem c656tl_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c656tll c656tlr (by decide +kernel) c656tll_closed c656tlr_closed
theorem c656trl_closed : every (GhostNGram.checkLocal c656M c656S 1) c656trl.values = true := by
  decide +kernel
theorem c656trr_closed : every (GhostNGram.checkLocal c656M c656S 1) c656trr.values = true := by
  decide +kernel
theorem c656tr_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c656trl c656trr (by decide +kernel) c656trl_closed c656trr_closed
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 1) c656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c656tl c656tr (by decide +kernel) c656tl_closed c656tr_closed
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 5372868657
noncomputable def c657t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f0333c003e0ccf800c33c0c400f1000c3f0300c0f0f0cd
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c657t⟩
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 2) c657t.values = true := by
  decide +kernel
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 5436868657
noncomputable def c658tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcfff3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c658tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f37f0d3337ccdf3c7ff1fcc40f1c3c7c0d
noncomputable def c658tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c658tll c658tlr
noncomputable def c658trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c3330c0030c0c0c3ccf8f3e30fbc3e0cfbf3e
noncomputable def c658trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f0cf333fccf0c3f30f0f0c00fc03c0cf
noncomputable def c658tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c658trl c658trr
noncomputable def c658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c658tl c658tr
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c658t⟩
theorem c658tll_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tll.values = true := by
  decide +kernel
theorem c658tlr_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tlr.values = true := by
  decide +kernel
theorem c658tl_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c658tll c658tlr (by decide +kernel) c658tll_closed c658tlr_closed
theorem c658trl_closed : every (GhostNGram.checkLocal c658M c658S 1) c658trl.values = true := by
  decide +kernel
theorem c658trr_closed : every (GhostNGram.checkLocal c658M c658S 1) c658trr.values = true := by
  decide +kernel
theorem c658tr_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c658trl c658trr (by decide +kernel) c658trl_closed c658trr_closed
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 1) c658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c658tl c658tr (by decide +kernel) c658tl_closed c658tr_closed
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 5564868657
noncomputable def c659tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c4f0f1fc3c7f031fccf0f031003c4333c0c0f3f03c30cc00030fc0c00330f0cc0f33c
noncomputable def c659tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff33c3ccf3f33fc30f00c3cc30f0333c00c33ccfbf33efc334fcf1ff3c4f0cd0ccfb00c3
noncomputable def c659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c659tl c659tr
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c659t⟩
theorem c659tl_closed : every (GhostNGram.checkLocal c659M c659S 2) c659tl.values = true := by
  decide +kernel
theorem c659tr_closed : every (GhostNGram.checkLocal c659M c659S 2) c659tr.values = true := by
  decide +kernel
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 2) c659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c659tl c659tr (by decide +kernel) c659tl_closed c659tr_closed
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 5756868657
noncomputable def c660tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c31fcc7cfc3cf3f3cfff3ff030f3f3000c3c30f3c3c3c
noncomputable def c660tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33eccf8c3e3f37fcdf0fbf0d3337ff1c3c7cf1f037ccd
noncomputable def c660tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c660tll c660tlr
noncomputable def c660trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30c0c33c0ff03c30fc030c0f003fcf8003300f303
noncomputable def c660trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33c0cf3c3ff0fc33fc0f0c3f00fcf0c00f303f30f
noncomputable def c660tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c660trl c660trr
noncomputable def c660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c660tl c660tr
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c660t⟩
theorem c660tll_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tll.values = true := by
  decide +kernel
theorem c660tlr_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tlr.values = true := by
  decide +kernel
theorem c660tl_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c660tll c660tlr (by decide +kernel) c660tll_closed c660tlr_closed
theorem c660trl_closed : every (GhostNGram.checkLocal c660M c660S 1) c660trl.values = true := by
  decide +kernel
theorem c660trr_closed : every (GhostNGram.checkLocal c660M c660S 1) c660trr.values = true := by
  decide +kernel
theorem c660tr_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c660trl c660trr (by decide +kernel) c660trl_closed c660trr_closed
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 1) c660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c660tl c660tr (by decide +kernel) c660tl_closed c660tr_closed
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 5884868657
noncomputable def c661t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c333e003cc030f3c0c400f1000c3f0300c0f0f0cd
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c661t⟩
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 2) c661t.values = true := by
  decide +kernel
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 5948868657
noncomputable def c662tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc31f0c7cfc3cf3f3cfff3ff030f3f3000c3c30f3c3c3c
noncomputable def c662tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc34ccd3037c0d3c37cf13fc70f1fcc40f133c7ff1
noncomputable def c662tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c662tll c662tlr
noncomputable def c662trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc333ccf8f3efcf8c3ef0f803e3f37fcdc0f833e
noncomputable def c662trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfcc3c0cfc33c00fc03fcf3c3cccf30fcc30f
noncomputable def c662tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c662trl c662trr
noncomputable def c662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c662tl c662tr
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c662t⟩
theorem c662tll_closed : every (GhostNGram.checkLocal c662M c662S 1) c662tll.values = true := by
  decide +kernel
theorem c662tlr_closed : every (GhostNGram.checkLocal c662M c662S 1) c662tlr.values = true := by
  decide +kernel
theorem c662tl_closed : every (GhostNGram.checkLocal c662M c662S 1) c662tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c662tll c662tlr (by decide +kernel) c662tll_closed c662tlr_closed
theorem c662trl_closed : every (GhostNGram.checkLocal c662M c662S 1) c662trl.values = true := by
  decide +kernel
theorem c662trr_closed : every (GhostNGram.checkLocal c662M c662S 1) c662trr.values = true := by
  decide +kernel
theorem c662tr_closed : every (GhostNGram.checkLocal c662M c662S 1) c662tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c662trl c662trr (by decide +kernel) c662trl_closed c662trr_closed
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 1) c662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c662tl c662tr (by decide +kernel) c662tl_closed c662tr_closed
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 6076868657
noncomputable def c663tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c663tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf8033ccfbc3e0cf8f3eff37ccd3f37f0dffc7c0d3334c3e
noncomputable def c663tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c663tll c663tlr
noncomputable def c663trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3fcfff30fcccf3f3cf3f303ccf33fccc33330cfc33cccf0f3
noncomputable def c663trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cccff33f3cf033cf0ffc3c30f303fc0fcc3f0cf
noncomputable def c663tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c663trl c663trr
noncomputable def c663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c663tl c663tr
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c663t⟩
theorem c663tll_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tll.values = true := by
  decide +kernel
theorem c663tlr_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tlr.values = true := by
  decide +kernel
theorem c663tl_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c663tll c663tlr (by decide +kernel) c663tll_closed c663tlr_closed
theorem c663trl_closed : every (GhostNGram.checkLocal c663M c663S 1) c663trl.values = true := by
  decide +kernel
theorem c663trr_closed : every (GhostNGram.checkLocal c663M c663S 1) c663trr.values = true := by
  decide +kernel
theorem c663tr_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c663trl c663trr (by decide +kernel) c663trl_closed c663trr_closed
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 1) c663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c663tl c663tr (by decide +kernel) c663tl_closed c663tr_closed
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 6204868657
noncomputable def c664t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f0333c333e03fc4f0cd003cc33fc3c0c403f0000c3f0300c0f000f1
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 3 3 2 0xf0c0), c664t⟩
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 2) c664t.values = true := by
  decide +kernel
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 6268868657
noncomputable def c665tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c03400f100fc430fc000c3f0300c0f0f031
noncomputable def c665tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c030f0033c00f30c0f8333e000cc000f
noncomputable def c665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c665tl c665tr
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c665t⟩
theorem c665tl_closed : every (GhostNGram.checkLocal c665M c665S 2) c665tl.values = true := by
  decide +kernel
theorem c665tr_closed : every (GhostNGram.checkLocal c665M c665S 2) c665tr.values = true := by
  decide +kernel
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 2) c665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c665tl c665tr (by decide +kernel) c665tl_closed c665tr_closed
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 6396868657
noncomputable def c666tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3c313cf3f3cf3f3ff030f3f3000c3c30f3c3c3c
noncomputable def c666tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3ef334fcdff37c0dfc37cf103c70f1ffc4ccd
noncomputable def c666tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c666tll c666tlr
noncomputable def c666trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfccff333cfcf30fcc33303cff3eccf8f3e00cf0f3
noncomputable def c666trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3c0cfc33c30f003f00fcc3cccf
noncomputable def c666tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c666trl c666trr
noncomputable def c666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c666tl c666tr
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c666t⟩
theorem c666tll_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tll.values = true := by
  decide +kernel
theorem c666tlr_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tlr.values = true := by
  decide +kernel
theorem c666tl_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c666tll c666tlr (by decide +kernel) c666tll_closed c666tlr_closed
theorem c666trl_closed : every (GhostNGram.checkLocal c666M c666S 1) c666trl.values = true := by
  decide +kernel
theorem c666trr_closed : every (GhostNGram.checkLocal c666M c666S 1) c666trr.values = true := by
  decide +kernel
theorem c666tr_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c666trl c666trr (by decide +kernel) c666trl_closed c666trr_closed
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 1) c666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c666tl c666tr (by decide +kernel) c666tl_closed c666tr_closed
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 7740868657
noncomputable def c667tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c430f13c0c4f33cfccf3f03100cf0f03cfc0f00330000c3f0300c0f0333c
noncomputable def c667tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f33ffccf0333cf33efccf83ccffc337fcf13c3343cf1fc3c40cf13f3c4333e
noncomputable def c667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c667tl c667tr
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c667t⟩
theorem c667tl_closed : every (GhostNGram.checkLocal c667M c667S 2) c667tl.values = true := by
  decide +kernel
theorem c667tr_closed : every (GhostNGram.checkLocal c667M c667S 2) c667tr.values = true := by
  decide +kernel
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 2) c667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c667tl c667tr (by decide +kernel) c667tl_closed c667tr_closed
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 9021028657
noncomputable def c668tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c4303c0cff03cf0000c3f0300c3c003f0
noncomputable def c668tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c0f020ccf8fccd003c40ff13c33403cd
noncomputable def c668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c668tl c668tr
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c668t⟩
theorem c668tl_closed : every (GhostNGram.checkLocal c668M c668S 2) c668tl.values = true := by
  decide +kernel
theorem c668tr_closed : every (GhostNGram.checkLocal c668M c668S 2) c668tr.values = true := by
  decide +kernel
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 2) c668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c668tl c668tr (by decide +kernel) c668tl_closed c668tr_closed
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 9021188657
noncomputable def c669tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc3f0f00f3c3fcf0fccc3ff30000c3f030ff0c030f0
noncomputable def c669tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3310fff0f0313f0c43cfc0c0f03c3c0c3f033fc
noncomputable def c669tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c669tll c669tlr
noncomputable def c669trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f334f30d3fc34f0cd03fc4f00d3fcc400f100fc4fc0d
noncomputable def c669trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf0ccf83f3e0033c303e3cf34ffcd03c083c3e
noncomputable def c669tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c669trl c669trr
noncomputable def c669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c669tl c669tr
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c669t⟩
theorem c669tll_closed : every (GhostNGram.checkLocal c669M c669S 2) c669tll.values = true := by
  decide +kernel
theorem c669tlr_closed : every (GhostNGram.checkLocal c669M c669S 2) c669tlr.values = true := by
  decide +kernel
theorem c669tl_closed : every (GhostNGram.checkLocal c669M c669S 2) c669tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c669tll c669tlr (by decide +kernel) c669tll_closed c669tlr_closed
theorem c669trl_closed : every (GhostNGram.checkLocal c669M c669S 2) c669trl.values = true := by
  decide +kernel
theorem c669trr_closed : every (GhostNGram.checkLocal c669M c669S 2) c669trr.values = true := by
  decide +kernel
theorem c669tr_closed : every (GhostNGram.checkLocal c669M c669S 2) c669tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c669trl c669trr (by decide +kernel) c669trl_closed c669trr_closed
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 2) c669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c669tl c669tr (by decide +kernel) c669tl_closed c669tr_closed
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 9021828657
noncomputable def c670tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f03c3cfcfc03cf0ff3c3fff00c3c3f330ffcc00c30000c3f030ff0c3f0f0
noncomputable def c670tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcf80ccf03c08f3cd3ff34333e3f33400f13c334f3313f0c403313fcc403cd
noncomputable def c670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c670tl c670tr
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c670t⟩
theorem c670tl_closed : every (GhostNGram.checkLocal c670M c670S 2) c670tl.values = true := by
  decide +kernel
theorem c670tr_closed : every (GhostNGram.checkLocal c670M c670S 2) c670tr.values = true := by
  decide +kernel
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 2) c670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c670tl c670tr (by decide +kernel) c670tl_closed c670tr_closed
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 9021988657
noncomputable def c671tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc310f3c0303c3c0c43f30000c3f0300ccc030f0
noncomputable def c671tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c0f020ccf803cd003c4f0cd033340302
noncomputable def c671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c671tl c671tr
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0xf0c0), c671t⟩
theorem c671tl_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tl.values = true := by
  decide +kernel
theorem c671tr_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tr.values = true := by
  decide +kernel
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 2) c671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c671tl c671tr (by decide +kernel) c671tl_closed c671tr_closed
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 9022148657
noncomputable def c672tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfc310f0f0f031fffc3fcf0fcfc0303cfc3c3ff300c3c3fc30000c3f030fccc03cf0
noncomputable def c672tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcf80ccf03c08000203008333e3cf34fccd00f3400f13ccc4ff313c334ffcd
noncomputable def c672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c672tl c672tr
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c672t⟩
theorem c672tl_closed : every (GhostNGram.checkLocal c672M c672S 2) c672tl.values = true := by
  decide +kernel
theorem c672tr_closed : every (GhostNGram.checkLocal c672M c672S 2) c672tr.values = true := by
  decide +kernel
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 2) c672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c672tl c672tr (by decide +kernel) c672tl_closed c672tr_closed
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 9022628657
noncomputable def c673t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333c0f320ccf803cd003c4f0cd03f34f0310ffc0303c0f3c00030fc0c030f00cfc00331
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c673t⟩
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 2) c673t.values = true := by
  decide +kernel
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 9023428657
noncomputable def c674tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf00c3c3f0f0033c3f330000c3f030ff0c3ff30
noncomputable def c674tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3310f3f0f0313f0c43c3cfcfc3fff00c0f030fc
noncomputable def c674tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c674tll c674tlr
noncomputable def c674trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfccd3cc34ff0d3c334f00d3fcc400f100fc4fc0d
noncomputable def c674trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf0ccf83f3e0033c303e3cf34ffcd03cc83c3e
noncomputable def c674tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c674trl c674trr
noncomputable def c674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c674tl c674tr
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c674t⟩
theorem c674tll_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tll.values = true := by
  decide +kernel
theorem c674tlr_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tlr.values = true := by
  decide +kernel
theorem c674tl_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c674tll c674tlr (by decide +kernel) c674tll_closed c674tlr_closed
theorem c674trl_closed : every (GhostNGram.checkLocal c674M c674S 2) c674trl.values = true := by
  decide +kernel
theorem c674trr_closed : every (GhostNGram.checkLocal c674M c674S 2) c674trr.values = true := by
  decide +kernel
theorem c674tr_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c674trl c674trr (by decide +kernel) c674trl_closed c674trr_closed
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 2) c674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c674tl c674tr (by decide +kernel) c674tl_closed c674tr_closed
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 9023748657
noncomputable def c675t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333c0ff20ccf80cf200f340f3200fc800f13c0c403310f3c00030fc0c030f00c0f0f0cd
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c675t⟩
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 2) c675t.values = true := by
  decide +kernel
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 10301028657
noncomputable def c676tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf0003c3f0f0033c3f330000c3f030ff0c3ff30
noncomputable def c676tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc4f0313f0c430fcfffc0303c0f0f03cfc
noncomputable def c676tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c676tll c676tlr
noncomputable def c676trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f334ff0d3c334fc0d003c403f13c034f30d
noncomputable def c676trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c3f3e0033c3c3e3ff3403020c0f8333e
noncomputable def c676tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c676trl c676trr
noncomputable def c676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c676tl c676tr
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c676t⟩
theorem c676tll_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tll.values = true := by
  decide +kernel
theorem c676tlr_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tlr.values = true := by
  decide +kernel
theorem c676tl_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c676tll c676tlr (by decide +kernel) c676tll_closed c676tlr_closed
theorem c676trl_closed : every (GhostNGram.checkLocal c676M c676S 2) c676trl.values = true := by
  decide +kernel
theorem c676trr_closed : every (GhostNGram.checkLocal c676M c676S 2) c676trr.values = true := by
  decide +kernel
theorem c676tr_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c676trl c676trr (by decide +kernel) c676trl_closed c676trr_closed
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 2) c676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c676tl c676tr (by decide +kernel) c676tl_closed c676tr_closed
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 10301188657
noncomputable def c677tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x12bb96eaacbd6ee5baab2f5b806caac04aec5baab2f5bb16eaac000a0001232f58800048c00000000600a9280001808a4a000060006b806caac
noncomputable def c677tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x24b72eee40030d8bbb995ea362eee6b7a8d8bbb9ac52000d854d7a80038b1ac520000a0400000032810152000d856b7a80038b1
noncomputable def c677tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682796673) c677tll c677tlr
noncomputable def c677trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1aee5b975806bb16e5d604aec5b975af5bb16e5d6000a01b169af58806c5a6adeab72eee4000316e3020000e5ba468000396e94a
noncomputable def c677trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xadeab72dd7c0092dcb75f35eab72dd7e57aadcb75f95ea362dd1eb7a8d8b747bd6ee5b97580000d8b71735ea362dd1c0032dcb75f
noncomputable def c677tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 80456639958) c677trl c677trr
noncomputable def c677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2575552003001) c677tl c677tr
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xe5b98b7006c5b96362c0018000), (unpackWindows 13 3 5 0x5eb704ae035eb7acaf535ea004af58d629015200180028000), c677t⟩
theorem c677tll_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tll.values = true := by
  decide +kernel
theorem c677tlr_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tlr.values = true := by
  decide +kernel
theorem c677tl_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682796673) c677tll c677tlr (by decide +kernel) c677tll_closed c677tlr_closed
theorem c677trl_closed : every (GhostNGram.checkLocal c677M c677S 2) c677trl.values = true := by
  decide +kernel
theorem c677trr_closed : every (GhostNGram.checkLocal c677M c677S 2) c677trr.values = true := by
  decide +kernel
theorem c677tr_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 80456639958) c677trl c677trr (by decide +kernel) c677trl_closed c677trr_closed
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 2) c677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2575552003001) c677tl c677tr (by decide +kernel) c677tl_closed c677tr_closed
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 10301828657
noncomputable def c678tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f03c3cff3c3f3f0fffc3f330ffcc00c30000c3f030ff0c3f0f0
noncomputable def c678tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcf80ccf3ff3403020ccf8f0cd3f334ff313f0c4f331003c4f3cd
noncomputable def c678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c678tl c678tr
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c678t⟩
theorem c678tl_closed : every (GhostNGram.checkLocal c678M c678S 2) c678tl.values = true := by
  decide +kernel
theorem c678tr_closed : every (GhostNGram.checkLocal c678M c678S 2) c678tr.values = true := by
  decide +kernel
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 2) c678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c678tl c678tr (by decide +kernel) c678tl_closed c678tr_closed
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 10301988657
noncomputable def c679t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf80ccf3c3340ccd00c08f031030c43330000c3f0300c0f000f1
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c679t⟩
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 2) c679t.values = true := by
  decide +kernel
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 10302148657
noncomputable def c680tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0313f0c4303cfcfc3fff00f0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c680tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcf80ccf0300803020ccf8f3cd3ff34f0cd3fcc400f13f3340002
noncomputable def c680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c680tl c680tr
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c680t⟩
theorem c680tl_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tl.values = true := by
  decide +kernel
theorem c680tr_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tr.values = true := by
  decide +kernel
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 2) c680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c680tl c680tr (by decide +kernel) c680tl_closed c680tr_closed
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 10302628657
noncomputable def c681t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333c0f320ccf80fcd3c33403cd00cc8f0310ffc0303c0f3c00030fc0c030f00cfc000f1
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c681t⟩
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 2) c681t.values = true := by
  decide +kernel
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 10303428657
noncomputable def c682tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c3f0f0033c3f330000c3f030ff0c3ff30
noncomputable def c682tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc4f0313f0c430fcfffc0303c0f0f03cfc
noncomputable def c682tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c682tll c682tlr
noncomputable def c682trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f334ff0d3c334fc0d003c403f13c034f30d
noncomputable def c682trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c3f3e0033c3c3e3ff3403320c0f8333e
noncomputable def c682tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c682trl c682trr
noncomputable def c682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c682tl c682tr
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c682t⟩
theorem c682tll_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tll.values = true := by
  decide +kernel
theorem c682tlr_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tlr.values = true := by
  decide +kernel
theorem c682tl_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c682tll c682tlr (by decide +kernel) c682tll_closed c682tlr_closed
theorem c682trl_closed : every (GhostNGram.checkLocal c682M c682S 2) c682trl.values = true := by
  decide +kernel
theorem c682trr_closed : every (GhostNGram.checkLocal c682M c682S 2) c682trr.values = true := by
  decide +kernel
theorem c682tr_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c682trl c682trr (by decide +kernel) c682trl_closed c682trr_closed
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 2) c682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c682tl c682tr (by decide +kernel) c682tl_closed c682tr_closed
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 10303588657
noncomputable def c683tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2ceec5baab0002b96e99c2cee01b2ab2f5b806caac000a0001232f58800048c00000000600a9280001808a4a0000600002b16e99c
noncomputable def c683tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xadea000e2c40548003615ac52000d85677a80038b1ac520000a0400000032812ceee5baab2f5bb96eaac01520000a040002dc7281
noncomputable def c683tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3254429084332) c683tll c683tlr
noncomputable def c683trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xae5b9738000396e382000a01b169af58806c5a69deab72eee6b7aadcbbb99dea362eee6b7a8d8bbb90166b72eee4000316e382
noncomputable def c683trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xadeab72dd7eb7a8d8b7470166b72dd7e77aadcb75f0000362dc5c0002dcb717bd6ec5b9758b3bb96e5d6bd6ee5b975a77a8d8b747
noncomputable def c683tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 771937986006) c683trl c683trr
noncomputable def c683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24039177145) c683tl c683tr
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xe5b98b7006c5b96362c0018000), (unpackWindows 10 3 5 0x2f5b9677adeb3bd4059deb1ac5202a40028000), c683t⟩
theorem c683tll_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tll.values = true := by
  decide +kernel
theorem c683tlr_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tlr.values = true := by
  decide +kernel
theorem c683tl_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3254429084332) c683tll c683tlr (by decide +kernel) c683tll_closed c683tlr_closed
theorem c683trl_closed : every (GhostNGram.checkLocal c683M c683S 2) c683trl.values = true := by
  decide +kernel
theorem c683trr_closed : every (GhostNGram.checkLocal c683M c683S 2) c683trr.values = true := by
  decide +kernel
theorem c683tr_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 771937986006) c683trl c683trr (by decide +kernel) c683trl_closed c683trr_closed
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 2) c683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24039177145) c683tl c683tr (by decide +kernel) c683tl_closed c683tr_closed
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 10303748657
noncomputable def c684t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf80ccf033c803f203fc800f13c334303c000c3f0303c0c40332
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c684t⟩
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 2) c684t.values = true := by
  decide +kernel
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 11644868657
noncomputable def c685tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f033cffc003c30f00f0f3c033000c3c30fcc03f0
noncomputable def c685tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c7cf13cc7f3103c7ffc30c7cfcfcf0cfc3ff3c31
noncomputable def c685tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c685tll c685tlr
noncomputable def c685trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf8f3eff34c3ef0f8ccdf337c0d3fc7ff1fc34fcd
noncomputable def c685trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf3c3ff0f033cc0ff03c0c3000c303003c30f
noncomputable def c685tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c685trl c685trr
noncomputable def c685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c685tl c685tr
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c685t⟩
theorem c685tll_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tll.values = true := by
  decide +kernel
theorem c685tlr_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tlr.values = true := by
  decide +kernel
theorem c685tl_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c685tll c685tlr (by decide +kernel) c685tll_closed c685tlr_closed
theorem c685trl_closed : every (GhostNGram.checkLocal c685M c685S 1) c685trl.values = true := by
  decide +kernel
theorem c685trr_closed : every (GhostNGram.checkLocal c685M c685S 1) c685trr.values = true := by
  decide +kernel
theorem c685tr_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c685trl c685trr (by decide +kernel) c685trl_closed c685trr_closed
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 1) c685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c685tl c685tr (by decide +kernel) c685tl_closed c685tr_closed
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 11836868657
noncomputable def c686tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c686tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdf037f0d3337cf1f0c7f3103c7ff1
noncomputable def c686tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c686tll c686tlr
noncomputable def c686trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0030c0c0c30cf8f3eff34c3ef0fbf3e
noncomputable def c686trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf033cccff33cf0f303fc0f0c3ff0f
noncomputable def c686tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c686trl c686trr
noncomputable def c686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c686tl c686tr
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c686t⟩
theorem c686tll_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tll.values = true := by
  decide +kernel
theorem c686tlr_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tlr.values = true := by
  decide +kernel
theorem c686tl_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c686tll c686tlr (by decide +kernel) c686tll_closed c686tlr_closed
theorem c686trl_closed : every (GhostNGram.checkLocal c686M c686S 1) c686trl.values = true := by
  decide +kernel
theorem c686trr_closed : every (GhostNGram.checkLocal c686M c686S 1) c686trr.values = true := by
  decide +kernel
theorem c686tr_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c686trl c686trr (by decide +kernel) c686trl_closed c686trr_closed
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 1) c686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c686tl c686tr (by decide +kernel) c686tl_closed c686tr_closed
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 11964868657
noncomputable def c687tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3cfcc3cf000c3c300cc3ff0
noncomputable def c687tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdffc7c0dfc340f1fff3c31fcc7cf1
noncomputable def c687tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c687tll c687tlr
noncomputable def c687trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033cfbf3e000fc3e3f37fcd30f833e
noncomputable def c687trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccffc3c0cf333c30f003cc0ff03cf0f
noncomputable def c687tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c687trl c687trr
noncomputable def c687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c687tl c687tr
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c687t⟩
theorem c687tll_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tll.values = true := by
  decide +kernel
theorem c687tlr_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tlr.values = true := by
  decide +kernel
theorem c687tl_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c687tll c687tlr (by decide +kernel) c687tll_closed c687tlr_closed
theorem c687trl_closed : every (GhostNGram.checkLocal c687M c687S 1) c687trl.values = true := by
  decide +kernel
theorem c687trr_closed : every (GhostNGram.checkLocal c687M c687S 1) c687trr.values = true := by
  decide +kernel
theorem c687tr_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c687trl c687trr (by decide +kernel) c687trl_closed c687trr_closed
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 1) c687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c687tl c687tr (by decide +kernel) c687tl_closed c687tr_closed
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 12156868657
noncomputable def c688tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c688tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdffc7c0dfc340f1fff3c31fcc7cf1
noncomputable def c688tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c688tll c688tlr
noncomputable def c688trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033cfbf3e000fc3e3f37fcd30f833e
noncomputable def c688trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccffc3c0cf333c30f003cc0ff03cf0f
noncomputable def c688tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c688trl c688trr
noncomputable def c688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c688tl c688tr
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c688t⟩
theorem c688tll_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tll.values = true := by
  decide +kernel
theorem c688tlr_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tlr.values = true := by
  decide +kernel
theorem c688tl_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c688tll c688tlr (by decide +kernel) c688tll_closed c688tlr_closed
theorem c688trl_closed : every (GhostNGram.checkLocal c688M c688S 1) c688trl.values = true := by
  decide +kernel
theorem c688trr_closed : every (GhostNGram.checkLocal c688M c688S 1) c688trr.values = true := by
  decide +kernel
theorem c688tr_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c688trl c688trr (by decide +kernel) c688trl_closed c688trr_closed
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 1) c688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c688tl c688tr (by decide +kernel) c688tl_closed c688tr_closed
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 12348868657
noncomputable def c689tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcfff3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c689tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d3c34ff1ffc4c0d03c4cf1f0c4f31fcc7cf1
noncomputable def c689tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c689tll c689tlr
noncomputable def c689trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3e00cfc3e0cf8f3eff3403e3337ccd3f34c3e
noncomputable def c689trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ff0f033cccff03c30f03cc00f303cf0f
noncomputable def c689tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c689trl c689trr
noncomputable def c689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c689tl c689tr
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c689t⟩
theorem c689tll_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tll.values = true := by
  decide +kernel
theorem c689tlr_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tlr.values = true := by
  decide +kernel
theorem c689tl_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c689tll c689tlr (by decide +kernel) c689tll_closed c689tlr_closed
theorem c689trl_closed : every (GhostNGram.checkLocal c689M c689S 1) c689trl.values = true := by
  decide +kernel
theorem c689trr_closed : every (GhostNGram.checkLocal c689M c689S 1) c689trr.values = true := by
  decide +kernel
theorem c689tr_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c689trl c689trr (by decide +kernel) c689trl_closed c689trr_closed
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 1) c689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c689tl c689tr (by decide +kernel) c689tl_closed c689tr_closed
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 12476868657
noncomputable def c690tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3c313cf3f3cf3f3ff030f3f3000c3c30f3c3c3c
noncomputable def c690tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0fbccd3f37fcdf037f0d03c7cf1ffc4ccd
noncomputable def c690tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c690tll c690tlr
noncomputable def c690trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccf33fccc0f330cfc333cfbf3e00cc333
noncomputable def c690trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3ff0f033cccff03c30fffcc00f303cf0f
noncomputable def c690tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c690trl c690trr
noncomputable def c690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c690tl c690tr
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c690t⟩
theorem c690tll_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tll.values = true := by
  decide +kernel
theorem c690tlr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tlr.values = true := by
  decide +kernel
theorem c690tl_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c690tll c690tlr (by decide +kernel) c690tll_closed c690tlr_closed
theorem c690trl_closed : every (GhostNGram.checkLocal c690M c690S 1) c690trl.values = true := by
  decide +kernel
theorem c690trr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690trr.values = true := by
  decide +kernel
theorem c690tr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c690trl c690trr (by decide +kernel) c690trl_closed c690trr_closed
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c690tl c690tr (by decide +kernel) c690tl_closed c690tr_closed
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 12604868657
noncomputable def c691tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3cfcf3ff030f3c3c03c3cf000c3c30fcc03f0
noncomputable def c691tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf037cf10fc7ff1f0c7f31f3f0ffcfff00f1
noncomputable def c691tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c691tll c691tlr
noncomputable def c691trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc33e3cfbf3eff34c3e3337ccd3f37c3e
noncomputable def c691trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ff0f033cccff03c30f03cc00f303cf0f
noncomputable def c691tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c691trl c691trr
noncomputable def c691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c691tl c691tr
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c691t⟩
theorem c691tll_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tll.values = true := by
  decide +kernel
theorem c691tlr_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tlr.values = true := by
  decide +kernel
theorem c691tl_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c691tll c691tlr (by decide +kernel) c691tll_closed c691tlr_closed
theorem c691trl_closed : every (GhostNGram.checkLocal c691M c691S 1) c691trl.values = true := by
  decide +kernel
theorem c691trr_closed : every (GhostNGram.checkLocal c691M c691S 1) c691trr.values = true := by
  decide +kernel
theorem c691tr_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c691trl c691trr (by decide +kernel) c691trl_closed c691trr_closed
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 1) c691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c691tl c691tr (by decide +kernel) c691tl_closed c691tr_closed
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 12668868657
noncomputable def c692tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c692tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc343f1ffc7c0dfcc40f13ff3ffcf0c7cf1
noncomputable def c692tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c692tll c692tlr
noncomputable def c692trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccf3efcf803330fbc3ef334fcdff3433e
noncomputable def c692trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccffc3c0cf333c30f003cc0ff03cf0f
noncomputable def c692tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c692trl c692trr
noncomputable def c692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c692tl c692tr
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c692t⟩
theorem c692tll_closed : every (GhostNGram.checkLocal c692M c692S 1) c692tll.values = true := by
  decide +kernel
theorem c692tlr_closed : every (GhostNGram.checkLocal c692M c692S 1) c692tlr.values = true := by
  decide +kernel
theorem c692tl_closed : every (GhostNGram.checkLocal c692M c692S 1) c692tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c692tll c692tlr (by decide +kernel) c692tll_closed c692tlr_closed
theorem c692trl_closed : every (GhostNGram.checkLocal c692M c692S 1) c692trl.values = true := by
  decide +kernel
theorem c692trr_closed : every (GhostNGram.checkLocal c692M c692S 1) c692trr.values = true := by
  decide +kernel
theorem c692tr_closed : every (GhostNGram.checkLocal c692M c692S 1) c692tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c692trl c692trr (by decide +kernel) c692trl_closed c692trr_closed
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 1) c692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c692tl c692tr (by decide +kernel) c692tl_closed c692tr_closed
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 12796868657
noncomputable def c693tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c693tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdf037f0d3337cf1f0c7f3103c7ff1
noncomputable def c693tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c693tll c693tlr
noncomputable def c693trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3fcf80330ccc33eff34c3ef0f8f3e
noncomputable def c693trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccffc3c0cf333c30f003cc0ff03cf0f
noncomputable def c693tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c693trl c693trr
noncomputable def c693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c693tl c693tr
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c693t⟩
theorem c693tll_closed : every (GhostNGram.checkLocal c693M c693S 1) c693tll.values = true := by
  decide +kernel
theorem c693tlr_closed : every (GhostNGram.checkLocal c693M c693S 1) c693tlr.values = true := by
  decide +kernel
theorem c693tl_closed : every (GhostNGram.checkLocal c693M c693S 1) c693tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c693tll c693tlr (by decide +kernel) c693tll_closed c693tlr_closed
theorem c693trl_closed : every (GhostNGram.checkLocal c693M c693S 1) c693trl.values = true := by
  decide +kernel
theorem c693trr_closed : every (GhostNGram.checkLocal c693M c693S 1) c693trr.values = true := by
  decide +kernel
theorem c693tr_closed : every (GhostNGram.checkLocal c693M c693S 1) c693tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c693trl c693trr (by decide +kernel) c693trl_closed c693trr_closed
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 1) c693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c693tl c693tr (by decide +kernel) c693tl_closed c693tr_closed
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 14140868657
noncomputable def c694tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c7f33c3c0c7f031fc0f0333c000c3f0300c0f0f33c
noncomputable def c694tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3fc0cff0f3fcfcff0ccf8f33efc3c4f0cdfc337f33e
noncomputable def c694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c694tl c694tr
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c694t⟩
theorem c694tl_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tl.values = true := by
  decide +kernel
theorem c694tr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tr.values = true := by
  decide +kernel
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 2) c694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c694tl c694tr (by decide +kernel) c694tl_closed c694tr_closed
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 15484868657
noncomputable def c695tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf0c3cf0f033cf3c3ff000c3c30fcc003c
noncomputable def c695tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1fcc40f133c7c31f3f3ffc30c4f31
noncomputable def c695tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c695tll c695tlr
noncomputable def c695trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd3337ccd3f34f0dffc4c0df037f0d
noncomputable def c695trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff030c0ff33fcf3e30fbc3e0cfbf3e
noncomputable def c695tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c695trl c695trr
noncomputable def c695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c695tl c695tr
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c695t⟩
theorem c695tll_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tll.values = true := by
  decide +kernel
theorem c695tlr_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tlr.values = true := by
  decide +kernel
theorem c695tl_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c695tll c695tlr (by decide +kernel) c695tll_closed c695tlr_closed
theorem c695trl_closed : every (GhostNGram.checkLocal c695M c695S 1) c695trl.values = true := by
  decide +kernel
theorem c695trr_closed : every (GhostNGram.checkLocal c695M c695S 1) c695trr.values = true := by
  decide +kernel
theorem c695tr_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c695trl c695trr (by decide +kernel) c695trl_closed c695trr_closed
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 1) c695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c695tl c695tr (by decide +kernel) c695tl_closed c695tr_closed
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 15612868657
noncomputable def c696tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c696tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3037cf1ffc7f31f3f3ffcf0c40f1
noncomputable def c696tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c696tll c696tlr
noncomputable def c696tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fff3e0cf8f3e030cc3eff3403ef334f0dfc34ccd3f37c3e
noncomputable def c696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c696tl c696tr
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c696t⟩
theorem c696tll_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tll.values = true := by
  decide +kernel
theorem c696tlr_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tlr.values = true := by
  decide +kernel
theorem c696tl_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c696tll c696tlr (by decide +kernel) c696tll_closed c696tlr_closed
theorem c696tr_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tr.values = true := by
  decide +kernel
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 1) c696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c696tl c696tr (by decide +kernel) c696tl_closed c696tr_closed
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 15676868657
noncomputable def c697tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c697tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff133c7cf13fc7f3130c7c313cc40f1
noncomputable def c697tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c697tll c697tlr
noncomputable def c697trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e3f37fcd00f8ccdf034f0dfc37ccd
noncomputable def c697trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff0cfc0ff33fc0c30cf8f3efcf803f
noncomputable def c697tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c697trl c697trr
noncomputable def c697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c697tl c697tr
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c697t⟩
theorem c697tll_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tll.values = true := by
  decide +kernel
theorem c697tlr_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tlr.values = true := by
  decide +kernel
theorem c697tl_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c697tll c697tlr (by decide +kernel) c697tll_closed c697tlr_closed
theorem c697trl_closed : every (GhostNGram.checkLocal c697M c697S 1) c697trl.values = true := by
  decide +kernel
theorem c697trr_closed : every (GhostNGram.checkLocal c697M c697S 1) c697trr.values = true := by
  decide +kernel
theorem c697tr_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c697trl c697trr (by decide +kernel) c697trl_closed c697trr_closed
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 1) c697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c697tl c697tr (by decide +kernel) c697tl_closed c697tr_closed
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 15804868657
noncomputable def c698tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff030f3f3000c3c300cc3cf0
noncomputable def c698tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc40f1f3c7c31fcf3cfcfff3f31
noncomputable def c698tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c698tll c698tlr
noncomputable def c698trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf8fcdff34ccdf034f0dfc37ccd
noncomputable def c698trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fff3ef0f833e3cf80c3
noncomputable def c698tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c698trl c698trr
noncomputable def c698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c698tl c698tr
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c698t⟩
theorem c698tll_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tll.values = true := by
  decide +kernel
theorem c698tlr_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tlr.values = true := by
  decide +kernel
theorem c698tl_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c698tll c698tlr (by decide +kernel) c698tll_closed c698tlr_closed
theorem c698trl_closed : every (GhostNGram.checkLocal c698M c698S 1) c698trl.values = true := by
  decide +kernel
theorem c698trr_closed : every (GhostNGram.checkLocal c698M c698S 1) c698trr.values = true := by
  decide +kernel
theorem c698tr_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c698trl c698trr (by decide +kernel) c698trl_closed c698trr_closed
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 1) c698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c698tl c698tr (by decide +kernel) c698tl_closed c698tr_closed
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 15996868657
noncomputable def c699tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c699tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf037ff130340f1fff3c31fcc7cf1
noncomputable def c699tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c699tll c699tlr
noncomputable def c699trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f803e30f8fcdfc34ccdf337fcd
noncomputable def c699trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fc3033cfbf3e000c0c3
noncomputable def c699tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c699trl c699trr
noncomputable def c699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c699tl c699tr
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c699t⟩
theorem c699tll_closed : every (GhostNGram.checkLocal c699M c699S 1) c699tll.values = true := by
  decide +kernel
theorem c699tlr_closed : every (GhostNGram.checkLocal c699M c699S 1) c699tlr.values = true := by
  decide +kernel
theorem c699tl_closed : every (GhostNGram.checkLocal c699M c699S 1) c699tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c699tll c699tlr (by decide +kernel) c699tll_closed c699tlr_closed
theorem c699trl_closed : every (GhostNGram.checkLocal c699M c699S 1) c699trl.values = true := by
  decide +kernel
theorem c699trr_closed : every (GhostNGram.checkLocal c699M c699S 1) c699trr.values = true := by
  decide +kernel
theorem c699tr_closed : every (GhostNGram.checkLocal c699M c699S 1) c699tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c699trl c699trr (by decide +kernel) c699trl_closed c699trr_closed
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 1) c699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c699tl c699tr (by decide +kernel) c699tl_closed c699tr_closed
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 16124868657
noncomputable def c700tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c700tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3037cf1ffc7f31f3f3ffcf0c40f1
noncomputable def c700tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c700tll c700tlr
noncomputable def c700tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fff3e0cf8f3e03ccc3eff3403ef334f0dfc34ccd3f37c3e
noncomputable def c700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c700tl c700tr
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c700t⟩
theorem c700tll_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tll.values = true := by
  decide +kernel
theorem c700tlr_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tlr.values = true := by
  decide +kernel
theorem c700tl_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c700tll c700tlr (by decide +kernel) c700tll_closed c700tlr_closed
theorem c700tr_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tr.values = true := by
  decide +kernel
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 1) c700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c700tl c700tr (by decide +kernel) c700tl_closed c700tr_closed
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 16188868657
noncomputable def c701tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c701tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3037cf1ffc7f31f3f3ffcf0c40f1
noncomputable def c701tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c701tll c701tlr
noncomputable def c701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fff3e0cf8f3e03ccc3eff3403ef334f0dfc34ccd3f37c3e
noncomputable def c701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c701tl c701tr
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c701t⟩
theorem c701tll_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tll.values = true := by
  decide +kernel
theorem c701tlr_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tlr.values = true := by
  decide +kernel
theorem c701tl_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c701tll c701tlr (by decide +kernel) c701tll_closed c701tlr_closed
theorem c701tr_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tr.values = true := by
  decide +kernel
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 1) c701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c701tl c701tr (by decide +kernel) c701tl_closed c701tr_closed
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 16252868657
noncomputable def c702tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c702tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3037cf1ffc7f31f3f3ffcf0c40f1
noncomputable def c702tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c702tll c702tlr
noncomputable def c702tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fff3e0cf8f3e03ccc3eff3403ef334f0dfc34ccd3f37c3e
noncomputable def c702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c702tl c702tr
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c702t⟩
theorem c702tll_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tll.values = true := by
  decide +kernel
theorem c702tlr_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tlr.values = true := by
  decide +kernel
theorem c702tl_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c702tll c702tlr (by decide +kernel) c702tll_closed c702tlr_closed
theorem c702tr_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tr.values = true := by
  decide +kernel
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 1) c702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c702tl c702tr (by decide +kernel) c702tl_closed c702tr_closed
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 16316868657
noncomputable def c703tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c703tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf037ff130340f1fff3c31fcc7cf1
noncomputable def c703tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c703tll c703tlr
noncomputable def c703trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f803e30f8fcdfc34ccdf337fcd
noncomputable def c703trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3f3cfbf3e03ccf3f
noncomputable def c703tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c703trl c703trr
noncomputable def c703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c703tl c703tr
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c703t⟩
theorem c703tll_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tll.values = true := by
  decide +kernel
theorem c703tlr_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tlr.values = true := by
  decide +kernel
theorem c703tl_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c703tll c703tlr (by decide +kernel) c703tll_closed c703tlr_closed
theorem c703trl_closed : every (GhostNGram.checkLocal c703M c703S 1) c703trl.values = true := by
  decide +kernel
theorem c703trr_closed : every (GhostNGram.checkLocal c703M c703S 1) c703trr.values = true := by
  decide +kernel
theorem c703tr_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c703trl c703trr (by decide +kernel) c703trl_closed c703trr_closed
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 1) c703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c703tl c703tr (by decide +kernel) c703tl_closed c703tr_closed
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 16444868657
noncomputable def c704tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f3cf000c3c30fcc03f0
noncomputable def c704tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1fcc40f1f3c7ffc33f3cfc3ff3c31
noncomputable def c704tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c704tll c704tlr
noncomputable def c704trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ef334fcdff37f0d3037c0d3c34ccd
noncomputable def c704trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fff3ef0f833e3cf80f3
noncomputable def c704tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c704trl c704trr
noncomputable def c704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c704tl c704tr
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c704t⟩
theorem c704tll_closed : every (GhostNGram.checkLocal c704M c704S 1) c704tll.values = true := by
  decide +kernel
theorem c704tlr_closed : every (GhostNGram.checkLocal c704M c704S 1) c704tlr.values = true := by
  decide +kernel
theorem c704tl_closed : every (GhostNGram.checkLocal c704M c704S 1) c704tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c704tll c704tlr (by decide +kernel) c704tll_closed c704tlr_closed
theorem c704trl_closed : every (GhostNGram.checkLocal c704M c704S 1) c704trl.values = true := by
  decide +kernel
theorem c704trr_closed : every (GhostNGram.checkLocal c704M c704S 1) c704trr.values = true := by
  decide +kernel
theorem c704tr_closed : every (GhostNGram.checkLocal c704M c704S 1) c704tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c704trl c704trr (by decide +kernel) c704trl_closed c704trr_closed
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 1) c704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c704tl c704tr (by decide +kernel) c704tl_closed c704tr_closed
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 16508868657
noncomputable def c705tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c705tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1f3c7c31f3f0ffcfff3f31
noncomputable def c705tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c705tll c705tlr
noncomputable def c705trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ef334fcdff37f0d3037c0d3c34ccd
noncomputable def c705trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fff3ef0f833e3cf80f3
noncomputable def c705tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c705trl c705trr
noncomputable def c705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c705tl c705tr
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c705t⟩
theorem c705tll_closed : every (GhostNGram.checkLocal c705M c705S 1) c705tll.values = true := by
  decide +kernel
theorem c705tlr_closed : every (GhostNGram.checkLocal c705M c705S 1) c705tlr.values = true := by
  decide +kernel
theorem c705tl_closed : every (GhostNGram.checkLocal c705M c705S 1) c705tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c705tll c705tlr (by decide +kernel) c705tll_closed c705tlr_closed
theorem c705trl_closed : every (GhostNGram.checkLocal c705M c705S 1) c705trl.values = true := by
  decide +kernel
theorem c705trr_closed : every (GhostNGram.checkLocal c705M c705S 1) c705trr.values = true := by
  decide +kernel
theorem c705tr_closed : every (GhostNGram.checkLocal c705M c705S 1) c705tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c705trl c705trr (by decide +kernel) c705trl_closed c705trr_closed
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 1) c705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c705tl c705tr (by decide +kernel) c705tl_closed c705tr_closed
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 16636868657
noncomputable def c706tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c706tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3037cf1ffc7f31f3f3ffcf0c40f1
noncomputable def c706tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c706tll c706tlr
noncomputable def c706trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbfcd00fbccd3c37f0d3334fcd
noncomputable def c706trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fc0f30cf8f3efcf83f3
noncomputable def c706tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c706trl c706trr
noncomputable def c706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c706tl c706tr
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c706t⟩
theorem c706tll_closed : every (GhostNGram.checkLocal c706M c706S 1) c706tll.values = true := by
  decide +kernel
theorem c706tlr_closed : every (GhostNGram.checkLocal c706M c706S 1) c706tlr.values = true := by
  decide +kernel
theorem c706tl_closed : every (GhostNGram.checkLocal c706M c706S 1) c706tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c706tll c706tlr (by decide +kernel) c706tll_closed c706tlr_closed
theorem c706trl_closed : every (GhostNGram.checkLocal c706M c706S 1) c706trl.values = true := by
  decide +kernel
theorem c706trr_closed : every (GhostNGram.checkLocal c706M c706S 1) c706trr.values = true := by
  decide +kernel
theorem c706tr_closed : every (GhostNGram.checkLocal c706M c706S 1) c706tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c706trl c706trr (by decide +kernel) c706trl_closed c706trr_closed
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 1) c706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c706tl c706tr (by decide +kernel) c706tl_closed c706tr_closed
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 16700868657
noncomputable def c707t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fcf0cd0ccf8f031000c3f0300c0f000f1
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c707t⟩
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 2) c707t.values = true := by
  decide +kernel
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 18044868657
noncomputable def c708tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333cf0f033cc0f3ff000f0c3cf3c3f30c3c3c3000c3030ccc33f0
noncomputable def c708tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff1f3c4ff1c3c7f3103c4cf1f0c7ffc30c7cfcfcf30fccff0f31
noncomputable def c708tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c708tll c708tlr
noncomputable def c708trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3eccf8f3ef0fb03e30f833eff37ccd3f37f0df034f0d333403e
noncomputable def c708trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff03fcf3ffcff0ff30ffcc3ff0f0c3fc0c0c3330fc3f
noncomputable def c708tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c708trl c708trr
noncomputable def c708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c708tl c708tr
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c708t⟩
theorem c708tll_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tll.values = true := by
  decide +kernel
theorem c708tlr_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tlr.values = true := by
  decide +kernel
theorem c708tl_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c708tll c708tlr (by decide +kernel) c708tll_closed c708tlr_closed
theorem c708trl_closed : every (GhostNGram.checkLocal c708M c708S 1) c708trl.values = true := by
  decide +kernel
theorem c708trr_closed : every (GhostNGram.checkLocal c708M c708S 1) c708trr.values = true := by
  decide +kernel
theorem c708tr_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c708trl c708trr (by decide +kernel) c708trl_closed c708trr_closed
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 1) c708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c708tl c708tr (by decide +kernel) c708tl_closed c708tr_closed
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 18172868657
noncomputable def c709t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f033ffc03e0ccf8f0c33c0c400f1000c3f0300c0f0f0cd
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c709t⟩
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 2) c709t.values = true := by
  decide +kernel
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 18236868657
noncomputable def c710tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c710tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf8003ccfbc3e0cf8f3eff37ccd3f37f0dffc7c0d3334c3e
noncomputable def c710tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c710tll c710tlr
noncomputable def c710trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0ffc30f0ccc3f30f3c3030cf03fc0c303300fc03cc0f0c3
noncomputable def c710trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ff03fcf3ffcfc33f30ffc3fccff0ff
noncomputable def c710tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c710trl c710trr
noncomputable def c710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c710tl c710tr
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c710t⟩
theorem c710tll_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tll.values = true := by
  decide +kernel
theorem c710tlr_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tlr.values = true := by
  decide +kernel
theorem c710tl_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c710tll c710tlr (by decide +kernel) c710tll_closed c710tlr_closed
theorem c710trl_closed : every (GhostNGram.checkLocal c710M c710S 1) c710trl.values = true := by
  decide +kernel
theorem c710trr_closed : every (GhostNGram.checkLocal c710M c710S 1) c710trr.values = true := by
  decide +kernel
theorem c710tr_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c710trl c710trr (by decide +kernel) c710trl_closed c710trr_closed
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 1) c710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c710tl c710tr (by decide +kernel) c710tl_closed c710tr_closed
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 18364868657
noncomputable def c711tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3cfcc3cf000c3c300cc3ff0
noncomputable def c711tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdffc7c0dfc340f1fff3c31fcc7cf1
noncomputable def c711tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c711tll c711tlr
noncomputable def c711trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f033cfbf3ef00fc3e3f37fcd30f833e
noncomputable def c711trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffcfc0ff33ffc3ff30ffc330fcf3f
noncomputable def c711tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c711trl c711trr
noncomputable def c711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c711tl c711tr
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c711t⟩
theorem c711tll_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tll.values = true := by
  decide +kernel
theorem c711tlr_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tlr.values = true := by
  decide +kernel
theorem c711tl_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c711tll c711tlr (by decide +kernel) c711tll_closed c711tlr_closed
theorem c711trl_closed : every (GhostNGram.checkLocal c711M c711S 1) c711trl.values = true := by
  decide +kernel
theorem c711trr_closed : every (GhostNGram.checkLocal c711M c711S 1) c711trr.values = true := by
  decide +kernel
theorem c711tr_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c711trl c711trr (by decide +kernel) c711trl_closed c711trr_closed
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 1) c711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c711tl c711tr (by decide +kernel) c711tl_closed c711tr_closed
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 18492868657
noncomputable def c712t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc333e3c30c333f3c0c400f1000c3f0300c0f0f0cd
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c712t⟩
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 2) c712t.values = true := by
  decide +kernel
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 18556868657
noncomputable def c713tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c713tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdf037f0d3337cf1f0c7f3103c7ff1
noncomputable def c713tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c713tll c713tlr
noncomputable def c713trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c003f00c3030cf8f3eff34c3ef0fbf3e
noncomputable def c713trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffcfc0ff33ffc3ff30ffc330fcf3f
noncomputable def c713tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c713trl c713trr
noncomputable def c713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c713tl c713tr
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c713t⟩
theorem c713tll_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tll.values = true := by
  decide +kernel
theorem c713tlr_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tlr.values = true := by
  decide +kernel
theorem c713tl_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c713tll c713tlr (by decide +kernel) c713tll_closed c713tlr_closed
theorem c713trl_closed : every (GhostNGram.checkLocal c713M c713S 1) c713trl.values = true := by
  decide +kernel
theorem c713trr_closed : every (GhostNGram.checkLocal c713M c713S 1) c713trr.values = true := by
  decide +kernel
theorem c713tr_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c713trl c713trr (by decide +kernel) c713trl_closed c713trr_closed
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 1) c713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c713tl c713tr (by decide +kernel) c713tl_closed c713tr_closed
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 18684868657
noncomputable def c714tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c714tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdffc7c0dfc340f1fff3c31fcc7cf1
noncomputable def c714tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c714tll c714tlr
noncomputable def c714trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333cfbf3ef0cfc3e3f37fcd30f833e
noncomputable def c714trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffcfc0ff33ffc3ff3cfff330fcf3f
noncomputable def c714tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c714trl c714trr
noncomputable def c714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c714tl c714tr
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c714t⟩
theorem c714tll_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tll.values = true := by
  decide +kernel
theorem c714tlr_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tlr.values = true := by
  decide +kernel
theorem c714tl_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c714tll c714tlr (by decide +kernel) c714tll_closed c714tlr_closed
theorem c714trl_closed : every (GhostNGram.checkLocal c714M c714S 1) c714trl.values = true := by
  decide +kernel
theorem c714trr_closed : every (GhostNGram.checkLocal c714M c714S 1) c714trr.values = true := by
  decide +kernel
theorem c714tr_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c714trl c714trr (by decide +kernel) c714trl_closed c714trr_closed
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 1) c714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c714tl c714tr (by decide +kernel) c714tl_closed c714tr_closed
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 18748868657
noncomputable def c715tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c715tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337c0d3c37f0df3c7ff1f0c7f3103c4c0d
noncomputable def c715tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c715tll c715tlr
noncomputable def c715trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccf3efcfbc3330fbc3e3f37fcd00f833e
noncomputable def c715trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffcfc0ff33ffc3ff3cfff330fcf3f
noncomputable def c715tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c715trl c715trr
noncomputable def c715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c715tl c715tr
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c715t⟩
theorem c715tll_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tll.values = true := by
  decide +kernel
theorem c715tlr_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tlr.values = true := by
  decide +kernel
theorem c715tl_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c715tll c715tlr (by decide +kernel) c715tll_closed c715tlr_closed
theorem c715trl_closed : every (GhostNGram.checkLocal c715M c715S 1) c715trl.values = true := by
  decide +kernel
theorem c715trr_closed : every (GhostNGram.checkLocal c715M c715S 1) c715trr.values = true := by
  decide +kernel
theorem c715tr_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c715trl c715trr (by decide +kernel) c715trl_closed c715trr_closed
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 1) c715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c715tl c715tr (by decide +kernel) c715tl_closed c715tr_closed
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 18876868657
noncomputable def c716tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c716tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdf037f0d3337cf1f0c7f3103c7ff1
noncomputable def c716tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c716tll c716tlr
noncomputable def c716trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3fcfbc33fccc33eff34c3ef0f8f3e
noncomputable def c716trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff03fccfff3fcf3fffccc3ff0fff3f
noncomputable def c716tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c716trl c716trr
noncomputable def c716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c716tl c716tr
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c716t⟩
theorem c716tll_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tll.values = true := by
  decide +kernel
theorem c716tlr_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tlr.values = true := by
  decide +kernel
theorem c716tl_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c716tll c716tlr (by decide +kernel) c716tll_closed c716tlr_closed
theorem c716trl_closed : every (GhostNGram.checkLocal c716M c716S 1) c716trl.values = true := by
  decide +kernel
theorem c716trr_closed : every (GhostNGram.checkLocal c716M c716S 1) c716trr.values = true := by
  decide +kernel
theorem c716tr_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c716trl c716trr (by decide +kernel) c716trl_closed c716trr_closed
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 1) c716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c716tl c716tr (by decide +kernel) c716tl_closed c716tr_closed
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 19004868657
noncomputable def c717tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3cf3c03f000c3c30fcc3ff0
noncomputable def c717tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf037cf10fc7ff1f0c7f31f3f0ffcfff00f1
noncomputable def c717tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c717tll c717tlr
noncomputable def c717trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc33e3cfbf3eff34c3e3337ccd3f37c3e
noncomputable def c717trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fff3f03fccff30ffc3f03cfcf3ffccf3f
noncomputable def c717tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c717trl c717trr
noncomputable def c717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c717tl c717tr
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c717t⟩
theorem c717tll_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tll.values = true := by
  decide +kernel
theorem c717tlr_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tlr.values = true := by
  decide +kernel
theorem c717tl_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c717tll c717tlr (by decide +kernel) c717tll_closed c717tlr_closed
theorem c717trl_closed : every (GhostNGram.checkLocal c717M c717S 1) c717trl.values = true := by
  decide +kernel
theorem c717trr_closed : every (GhostNGram.checkLocal c717M c717S 1) c717trr.values = true := by
  decide +kernel
theorem c717tr_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c717trl c717trr (by decide +kernel) c717trl_closed c717trr_closed
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 1) c717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c717tl c717tr (by decide +kernel) c717tl_closed c717tr_closed
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 19068868657
noncomputable def c718tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c718tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc343f1ffc7c0dfcc40f13ff3ffcf0c7cf1
noncomputable def c718tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c718tll c718tlr
noncomputable def c718trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccf3efcfbc3330fbc3ef334fcdff3433e
noncomputable def c718trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffcfc0ff33ffc3ff3cfff330fcf3f
noncomputable def c718tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c718trl c718trr
noncomputable def c718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c718tl c718tr
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c718t⟩
theorem c718tll_closed : every (GhostNGram.checkLocal c718M c718S 1) c718tll.values = true := by
  decide +kernel
theorem c718tlr_closed : every (GhostNGram.checkLocal c718M c718S 1) c718tlr.values = true := by
  decide +kernel
theorem c718tl_closed : every (GhostNGram.checkLocal c718M c718S 1) c718tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c718tll c718tlr (by decide +kernel) c718tll_closed c718tlr_closed
theorem c718trl_closed : every (GhostNGram.checkLocal c718M c718S 1) c718trl.values = true := by
  decide +kernel
theorem c718trr_closed : every (GhostNGram.checkLocal c718M c718S 1) c718trr.values = true := by
  decide +kernel
theorem c718tr_closed : every (GhostNGram.checkLocal c718M c718S 1) c718tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c718trl c718trr (by decide +kernel) c718trl_closed c718trr_closed
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 1) c718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c718tl c718tr (by decide +kernel) c718tl_closed c718tr_closed
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 19132868657
noncomputable def c719tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf8f0cdfc334f031000c3f0300c0f000f1
noncomputable def c719tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3cff3fefc0cc33fefccf8f0fefc3f8f3fe
noncomputable def c719tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62270) c719tll c719tlr
noncomputable def c719trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fff0ff033fff33ffc0fc333f3ccfcf0ff
noncomputable def c719trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc3fff3fffff3ffff3fc33ff3cffc0fff
noncomputable def c719tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64767) c719trl c719trr
noncomputable def c719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258291) c719tl c719tr
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xfcf0c0), c719t⟩
theorem c719tll_closed : every (GhostNGram.checkLocal c719M c719S 2) c719tll.values = true := by
  decide +kernel
theorem c719tlr_closed : every (GhostNGram.checkLocal c719M c719S 2) c719tlr.values = true := by
  decide +kernel
theorem c719tl_closed : every (GhostNGram.checkLocal c719M c719S 2) c719tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62270) c719tll c719tlr (by decide +kernel) c719tll_closed c719tlr_closed
theorem c719trl_closed : every (GhostNGram.checkLocal c719M c719S 2) c719trl.values = true := by
  decide +kernel
theorem c719trr_closed : every (GhostNGram.checkLocal c719M c719S 2) c719trr.values = true := by
  decide +kernel
theorem c719tr_closed : every (GhostNGram.checkLocal c719M c719S 2) c719tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64767) c719trl c719trr (by decide +kernel) c719trl_closed c719trr_closed
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 2) c719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258291) c719tl c719tr (by decide +kernel) c719tl_closed c719tr_closed
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 19196868657
noncomputable def c720tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c720tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f37f0d3337ccdf3c7ff1f0c7f3103c7c0d
noncomputable def c720tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c720tll c720tlr
noncomputable def c720trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcff3303cfcf33cfbf3e30fbc3e0cfbc33
noncomputable def c720trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffff3f30ffc3f3cfc0ff
noncomputable def c720tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c720trl c720trr
noncomputable def c720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c720tl c720tr
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c720t⟩
theorem c720tll_closed : every (GhostNGram.checkLocal c720M c720S 1) c720tll.values = true := by
  decide +kernel
theorem c720tlr_closed : every (GhostNGram.checkLocal c720M c720S 1) c720tlr.values = true := by
  decide +kernel
theorem c720tl_closed : every (GhostNGram.checkLocal c720M c720S 1) c720tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c720tll c720tlr (by decide +kernel) c720tll_closed c720tlr_closed
theorem c720trl_closed : every (GhostNGram.checkLocal c720M c720S 1) c720trl.values = true := by
  decide +kernel
theorem c720trr_closed : every (GhostNGram.checkLocal c720M c720S 1) c720trr.values = true := by
  decide +kernel
theorem c720tr_closed : every (GhostNGram.checkLocal c720M c720S 1) c720tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c720trl c720trr (by decide +kernel) c720trl_closed c720trr_closed
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 1) c720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c720tl c720tr (by decide +kernel) c720tl_closed c720tr_closed
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 20540868657
noncomputable def c721t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf80cff03fc4f0cd3f33433fc3c0c403f0000c3f0300c0f000f1
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c721t⟩
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 2) c721t.values = true := by
  decide +kernel
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 21820868657
noncomputable def c722tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ccc4f0313f0c430fc0c0f03c3c0f3f3f3f0fc3c3fcf0fccc00030fc0c3fc30ffcc3fff0
noncomputable def c722tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fc3f3e003fc3c3e3ff34303e0ccf8fccd3fc34f0cd3f03400f100fc4f00d3cc34f3cd
noncomputable def c722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c722tl c722tr
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c722t⟩
theorem c722tl_closed : every (GhostNGram.checkLocal c722M c722S 2) c722tl.values = true := by
  decide +kernel
theorem c722tr_closed : every (GhostNGram.checkLocal c722M c722S 2) c722tr.values = true := by
  decide +kernel
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 2) c722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c722tl c722tr (by decide +kernel) c722tl_closed c722tr_closed
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part150
