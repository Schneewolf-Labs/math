import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part077
noncomputable def c504M : Machine 4 := unpackMachine4 2398759207
noncomputable def c504tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc40031300c40f31c0f000fc000003000000f030fc0
noncomputable def c504tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd3c0343f0d3fc34fff13c3c40cf10ffc4300d
noncomputable def c504tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c504tll c504tlr
noncomputable def c504trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fce00f3833ce03f383cf2003c830f2033c803f2
noncomputable def c504trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0ff3fccc00f03c3fc3f3f00cc0f3330fcccff3
noncomputable def c504tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c504trl c504trr
noncomputable def c504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c504tl c504tr
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0x3c3300), c504t⟩
theorem c504tll_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tll.values = true := by
  decide +kernel
theorem c504tlr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tlr.values = true := by
  decide +kernel
theorem c504tl_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c504tll c504tlr (by decide +kernel) c504tll_closed c504tlr_closed
theorem c504trl_closed : every (GhostNGram.checkLocal c504M c504S 2) c504trl.values = true := by
  decide +kernel
theorem c504trr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504trr.values = true := by
  decide +kernel
theorem c504tr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c504trl c504trr (by decide +kernel) c504trl_closed c504trr_closed
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 2) c504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c504tl c504tr (by decide +kernel) c504tl_closed c504tr_closed
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 8798759207
noncomputable def c505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3334fcd0034c0d3c340f133c4f000000c0000c4ff1
noncomputable def c505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfcfcf00fcc3c333cccc0330fc83cec0cf0f3
noncomputable def c505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c505tl c505tr
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c505t⟩
theorem c505tl_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tl.values = true := by
  decide +kernel
theorem c505tr_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tr.values = true := by
  decide +kernel
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c505tl c505tr (by decide +kernel) c505tl_closed c505tr_closed
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 21598759207
noncomputable def c506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccd3f3430d3fc4c0d3c340f133c4fc00000cc000c43f1
noncomputable def c506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff03f0fcf3f3ccff33303cf0330fc83ce0ccf0f3
noncomputable def c506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c506tl c506tr
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c506t⟩
theorem c506tl_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tl.values = true := by
  decide +kernel
theorem c506tr_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tr.values = true := by
  decide +kernel
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c506tl c506tr (by decide +kernel) c506tl_closed c506tr_closed
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 1125159227
noncomputable def c507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dc0c4cf1f3c7ccc000300c3330031
noncomputable def c507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033cff8ffefffbcf203cb0f233c83fe
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c507t⟩
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tl.values = true := by
  decide +kernel
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tr.values = true := by
  decide +kernel
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 1125159327
noncomputable def c508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cccf0f30ff8f0d03cb0333fc403133c4ccc000030c3f30c0d
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c508t⟩
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  decide +kernel
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 1125159427
noncomputable def c509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30333ffbffe03c8c0df0343fe33c7cfc00c7c3c0003c0033f3cf1
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c509t⟩
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  decide +kernel
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 1125159447
noncomputable def c510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffec0cc3fef0340f23ff8cf1f3c7cfc0000cfc00c4c0d
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c510t⟩
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  decide +kernel
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 1125159467
noncomputable def c511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30333ffbffef0fbc0d03c83fef3c403133c4cfc0003c00f3f0c0d
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c511t⟩
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  decide +kernel
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 1125159527
noncomputable def c512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40310cc43fc00003c033f0ffc
noncomputable def c512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf333c3cc3fe3034f0d03cb033
noncomputable def c512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c512tl c512tr
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c512t⟩
theorem c512tl_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tl.values = true := by
  decide +kernel
theorem c512tr_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tr.values = true := by
  decide +kernel
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c512tl c512tr (by decide +kernel) c512tl_closed c512tr_closed
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 1125159567
noncomputable def c513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc0f20ff8cf10000cfc00c4c0d
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c513t⟩
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  decide +kernel
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 2408359207
noncomputable def c514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd3037c0d3334cf10000031c0c7cf1
noncomputable def c514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3ffbffec0cc3fec3c8cf2f3cb3fe
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c514t⟩
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tl.values = true := by
  decide +kernel
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tr.values = true := by
  decide +kernel
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 15208359207
noncomputable def c515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccd303400dc037c0d33c40f1c3c40310000c00c0c7cf1
noncomputable def c515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cf03ffffb3fe3ff8033ffcb3f23fcbcf2c3c8cf20fc83fe
noncomputable def c515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c515tl c515tr
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c515t⟩
theorem c515tl_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tl.values = true := by
  decide +kernel
theorem c515tr_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tr.values = true := by
  decide +kernel
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c515tl c515tr (by decide +kernel) c515tl_closed c515tr_closed
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 1131559207
noncomputable def c516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30333ffbffef3fbc3e33f83fef0cbcf13037c31000003133c40f2
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c516t⟩
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  decide +kernel
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 1141159207
noncomputable def c517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cf3f3c0cc0f20ffb3333034cf13fc403100003c00cc4f0d
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c517t⟩
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  decide +kernel
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 8830759207
noncomputable def c518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccd3f34c0d3fc400d3c340f133c4f000000c0000c43f1
noncomputable def c518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f00f0fcf3f3cc3c333cccc0330fc83fec0cf0f3
noncomputable def c518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c518tl c518tr
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c518t⟩
theorem c518tl_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tl.values = true := by
  decide +kernel
theorem c518tr_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tr.values = true := by
  decide +kernel
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c518tl c518tr (by decide +kernel) c518tl_closed c518tr_closed
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 21630759207
noncomputable def c519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd0fc4c0d0c340310000cc03f00cf1
noncomputable def c519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff0fcf03fc3ff03303c83f20ff80f3
noncomputable def c519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c519tl c519tr
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c519t⟩
theorem c519tl_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tl.values = true := by
  decide +kernel
theorem c519tr_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tr.values = true := by
  decide +kernel
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c519tl c519tr (by decide +kernel) c519tl_closed c519tr_closed
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 2497959227
noncomputable def c520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf03cb03333cc031000000c0330c0d
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c520t⟩
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  decide +kernel
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 2497959247
noncomputable def c521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd0034c0d03343cc000000c0330031
noncomputable def c521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033ccf300cf03303cc3f3
noncomputable def c521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c521tl c521tr
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c521t⟩
theorem c521tl_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tl.values = true := by
  decide +kernel
theorem c521tr_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tr.values = true := by
  decide +kernel
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c521tl c521tr (by decide +kernel) c521tl_closed c521tr_closed
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 2497959287
noncomputable def c522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfc0cccf3003cc0d00000cc00c40f2
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c522t⟩
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  decide +kernel
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 2497959327
noncomputable def c523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfcfccff3c3cf033cccccf33c3403130340cc00003000f300f2
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c523t⟩
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  decide +kernel
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 2497959347
noncomputable def c524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfcfccff3c3cf033cccccf33c3433130343cc00000cc00c40f2
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c524t⟩
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  decide +kernel
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 2497959447
noncomputable def c525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f03333ccc0d00000fc00c40f2
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c525t⟩
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  decide +kernel
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 2497959527
noncomputable def c526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f3f33fcf0f3c0cf33333ccf0d0cc4c0d0ff00000f000fc00c40f2
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c526t⟩
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  decide +kernel
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 2497959567
noncomputable def c527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c8cf23337ccd03cb03130370fc00000fc00c7c0d
noncomputable def c527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc03c3cfcf3f03333ccff20fcb3f2ffcbcf3
noncomputable def c527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c527tl c527tr
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c527t⟩
theorem c527tl_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tl.values = true := by
  decide +kernel
theorem c527tr_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tr.values = true := by
  decide +kernel
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c527tl c527tr (by decide +kernel) c527tl_closed c527tr_closed
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 5077159207
noncomputable def c528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfcfccff3c3cf033cccccf30338f0d03c8031000030030343ce
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c528t⟩
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  decide +kernel
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 5109159207
noncomputable def c529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f3f33fcf0f3c0cf33333cc0fe3c340f20cc40000f0003130343fe
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c529t⟩
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  decide +kernel
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 8897959207
noncomputable def c530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff30f3ccf3cccf0f3cfccf0d03c803100003003037033
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c530t⟩
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  decide +kernel
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 10177959207
noncomputable def c531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff30f3ccf3cccf0f3cfccf0d03c833100000313037033
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c531t⟩
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  decide +kernel
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 11477159207
noncomputable def c532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8c0d3c34cf1000030000c4ff1
noncomputable def c532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f3f33fcf0f30f3b033cccccf3
noncomputable def c532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c532tl c532tr
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c532t⟩
theorem c532tl_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tl.values = true := by
  decide +kernel
theorem c532tr_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tr.values = true := by
  decide +kernel
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c532tl c532tr (by decide +kernel) c532tl_closed c532tr_closed
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 11509159207
noncomputable def c533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3323fc4c0d3c3433100003c000c4cf1
noncomputable def c533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f3f33fcf0f30ffb033cccccf3
noncomputable def c533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c533tl c533tr
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c533t⟩
theorem c533tl_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tl.values = true := by
  decide +kernel
theorem c533tr_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tr.values = true := by
  decide +kernel
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c533tl c533tr (by decide +kernel) c533tl_closed c533tr_closed
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 15297959227
noncomputable def c534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2c0c4c0df037ccc000300c3330031
noncomputable def c534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccf333cbcf2c0cfcf3
noncomputable def c534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c534tl c534tr
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c534t⟩
theorem c534tl_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tl.values = true := by
  decide +kernel
theorem c534tr_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tr.values = true := by
  decide +kernel
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c534tl c534tr (by decide +kernel) c534tl_closed c534tr_closed
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 15297959327
noncomputable def c535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffcfccff3c3cf033cccccf33c340313034ccc000030c3f300f2
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c535t⟩
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  decide +kernel
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 15297959447
noncomputable def c536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcf3c0cccf30ffcc0df037cfc0000cfc00c40f2
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c536t⟩
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  decide +kernel
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 15297959527
noncomputable def c537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30340310cc43fc00003c033f0ffc
noncomputable def c537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff3f33fcf0f303cb033cccccf3
noncomputable def c537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c537tl c537tr
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c537t⟩
theorem c537tl_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tl.values = true := by
  decide +kernel
theorem c537tr_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tr.values = true := by
  decide +kernel
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c537tl c537tr (by decide +kernel) c537tl_closed c537tr_closed
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 16597159207
noncomputable def c538tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf33400f2030373ff10c03430cdcf3c73031cc3c43f00000003300000c733f1
noncomputable def c538tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf3f00ffcc03f00fcc0ff330cfc0f330c3ccc03330f38cfce00ccc0cf3
noncomputable def c538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c538tl c538tr
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c538t⟩
theorem c538tl_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tl.values = true := by
  decide +kernel
theorem c538tr_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tr.values = true := by
  decide +kernel
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 2) c538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c538tl c538tr (by decide +kernel) c538tl_closed c538tr_closed
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 16629159207
noncomputable def c539t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff03fccc03f0c3ccc0fe300cc03f30c334300d03c3400310000033c0cc0c400f2
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c539t⟩
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 2) c539t.values = true := by
  decide +kernel
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 21697959207
noncomputable def c540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc3ff33cf333c3cf3f303c8c0d3c3403100003c00cc7033
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c540t⟩
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  decide +kernel
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 22997159207
noncomputable def c541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c83f23c34ccd3f343f13fc4031000030033c4c0d
noncomputable def c541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03fccff0ff33cf3f3c0cf333c3ccff3
noncomputable def c541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c541tl c541tr
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c541t⟩
theorem c541tl_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tl.values = true := by
  decide +kernel
theorem c541tr_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tr.values = true := by
  decide +kernel
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c541tl c541tr (by decide +kernel) c541tl_closed c541tr_closed
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 23029159207
noncomputable def c542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f340f23034f0d3334cf10fc403100003c00cc4ff1
noncomputable def c542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0ff33fc3fccf3cfcf3330ffb033c3ccff3
noncomputable def c542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c542tl c542tr
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c542t⟩
theorem c542tl_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tl.values = true := by
  decide +kernel
theorem c542tr_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tr.values = true := by
  decide +kernel
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c542tl c542tr (by decide +kernel) c542tl_closed c542tr_closed
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 862775267
noncomputable def c543tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d00cb03130c4c0d3033c0c000000cc030031
noncomputable def c543tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf33f3c80ce03cb0f233cb0ce
noncomputable def c543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c543tl c543tr
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c543t⟩
theorem c543tl_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tl.values = true := by
  decide +kernel
theorem c543tr_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tr.values = true := by
  decide +kernel
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c543tl c543tr (by decide +kernel) c543tl_closed c543tr_closed
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 766775267
noncomputable def c544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0d00c8c3100c70313037c0c333300c000000c3033ccc
noncomputable def c544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f333cfcf3cfcf03e03f8cf203cb0f2f3cb0fe
noncomputable def c544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c544tl c544tr
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c544t⟩
theorem c544tl_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tl.values = true := by
  decide +kernel
theorem c544tr_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tr.values = true := by
  decide +kernel
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c544tl c544tr (by decide +kernel) c544tl_closed c544tr_closed
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 1326775367
noncomputable def c545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03203c80fe00c4c3100030000030c0d
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c545t⟩
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  decide +kernel
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 14126775367
noncomputable def c546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03203c80fe00c4c310003c000030c0d
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c546t⟩
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  decide +kernel
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 840375387
noncomputable def c547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33380333034c3203cbc31003400c0000c0000c700d
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c547t⟩
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  decide +kernel
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 853175387
noncomputable def c548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccce3f38f323c34c3203cbff1fcc7cf100c4000003030cf0c4c0d
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c548t⟩
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  decide +kernel
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 856375387
noncomputable def c549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccce3f38f323c34c3203c8c0df3c7ff1f0c40000030031fcc430d
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c549t⟩
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  decide +kernel
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 888375387
noncomputable def c550tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc7f31f3c403100003000033c31
noncomputable def c550tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccfe3ff8f323c343cd30c80f2
noncomputable def c550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c550tl c550tr
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c550t⟩
theorem c550tl_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tl.values = true := by
  decide +kernel
theorem c550tr_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tr.values = true := by
  decide +kernel
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c550tl c550tr (by decide +kernel) c550tl_closed c550tr_closed
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 891575387
noncomputable def c551tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c37cf1ffc4c0d00c7c31000000c0c33f31
noncomputable def c551tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333f83fe3ff80f23f34c323cc83f2
noncomputable def c551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c551tl c551tr
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c551t⟩
theorem c551tl_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tl.values = true := by
  decide +kernel
theorem c551tr_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tr.values = true := by
  decide +kernel
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c551tl c551tr (by decide +kernel) c551tl_closed c551tr_closed
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 1310775467
noncomputable def c552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c4331fcc403c00000c00f00031
noncomputable def c552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ccce3f38f323034f0d30c80f2
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c552t⟩
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tl.values = true := by
  decide +kernel
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tr.values = true := by
  decide +kernel
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 2590775467
noncomputable def c553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf034ccdc3c7c3103c4c0dfcf033c3cf0c3c000003cf0f0031
noncomputable def c553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3fcceffc8cce0c3fcf20fc80f230cbc3233c8ff2
noncomputable def c553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c553tl c553tr
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c553t⟩
theorem c553tl_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tl.values = true := by
  decide +kernel
theorem c553tr_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tr.values = true := by
  decide +kernel
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c553tl c553tr (by decide +kernel) c553tl_closed c553tr_closed
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 3870775467
noncomputable def c554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f30c80f2333bc31000003c00c4c0d
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c554t⟩
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  decide +kernel
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 7710775467
noncomputable def c555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3338fce3cc8f0d30c80f2ffc7f31f3c4031000003cf0c4c0d
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c555t⟩
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 1) c555t.values = true := by
  decide +kernel
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 8990775467
noncomputable def c556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3338fce3cc8f0d30c80f2ffc7f31f3c4031000003cf0c4c0d
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c556t⟩
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  decide +kernel
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 14110775467
noncomputable def c557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff1f0c7f31f3c403c0000cc03f00031
noncomputable def c557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccce3f38f320c34f0d30c80f2
noncomputable def c557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c557tl c557tr
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c557t⟩
theorem c557tl_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tl.values = true := by
  decide +kernel
theorem c557tr_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tr.values = true := by
  decide +kernel
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c557tl c557tr (by decide +kernel) c557tl_closed c557tr_closed
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 16670775467
noncomputable def c558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f0c4c0df037c3c000003c30f0031
noncomputable def c558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccce03c8cf2f3cbcce
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c558t⟩
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tl.values = true := by
  decide +kernel
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tr.values = true := by
  decide +kernel
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 20510775467
noncomputable def c559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c4331fcc403100000c000f3c31
noncomputable def c559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccce3f38f323034f0d30c80f2
noncomputable def c559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c559tl c559tr
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c559t⟩
theorem c559tl_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tl.values = true := by
  decide +kernel
theorem c559tr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tr.values = true := by
  decide +kernel
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c559tl c559tr (by decide +kernel) c559tl_closed c559tr_closed
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 21790775467
noncomputable def c560tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c4f3cfcf003130f3c3c000030000f033c
noncomputable def c560tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3c37f0d0334c0d03c7cf1ffc7c0d
noncomputable def c560tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c560tll c560tlr
noncomputable def c560trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2fcc80f233cbc323f37fcd30c8f32
noncomputable def c560trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3fff3833f3cffcce3fcbff23338fce
noncomputable def c560tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c560trl c560trr
noncomputable def c560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c560tl c560tr
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c560t⟩
theorem c560tll_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tll.values = true := by
  decide +kernel
theorem c560tlr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tlr.values = true := by
  decide +kernel
theorem c560tl_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c560tll c560tlr (by decide +kernel) c560tll_closed c560tlr_closed
theorem c560trl_closed : every (GhostNGram.checkLocal c560M c560S 1) c560trl.values = true := by
  decide +kernel
theorem c560trr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560trr.values = true := by
  decide +kernel
theorem c560tr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c560trl c560trr (by decide +kernel) c560trl_closed c560trr_closed
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c560tl c560tr (by decide +kernel) c560tl_closed c560tr_closed
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 23070775467
noncomputable def c561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3338fce3cc8f0d30c80f2ffc7f31f3c4031000003cf0c4c0d
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c561t⟩
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  decide +kernel
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 1342775467
noncomputable def c562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf03c8c3e33fbc3130340fc000003c00c4c32
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c562t⟩
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  decide +kernel
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 2622775467
noncomputable def c563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dfcc7cf1ffc4031000030000f3c31
noncomputable def c563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccfe3ff8f3203343cd30c80f2
noncomputable def c563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c563tl c563tr
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c563t⟩
theorem c563tl_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tl.values = true := by
  decide +kernel
theorem c563tr_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tr.values = true := by
  decide +kernel
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c563tl c563tr (by decide +kernel) c563tl_closed c563tr_closed
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 7742775467
noncomputable def c564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccfe3ff8f323c34c3203cbff1fcc7cf100c40000c0003cf0c4c0d
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c564t⟩
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  decide +kernel
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 9022775467
noncomputable def c565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccfe3ff8f323c34c3203cbff1fcc7cf1f0c400000f00310cc4c0d
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c565t⟩
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 1) c565t.values = true := by
  decide +kernel
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 14142775467
noncomputable def c566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3200c7c313034cfc000003cf0f3cfc
noncomputable def c566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffcfe03cbc3e33f8cff
noncomputable def c566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c566tl c566tr
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c566t⟩
theorem c566tl_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tl.values = true := by
  decide +kernel
theorem c566tr_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tr.values = true := by
  decide +kernel
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c566tl c566tr (by decide +kernel) c566tl_closed c566tr_closed
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 15422775467
noncomputable def c567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0df037f3c00c7c31f0f033c000003c30f0f3c
noncomputable def c567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfef3f83ff03c8cf2f334c32f0cbcf2
noncomputable def c567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c567tl c567tr
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c567t⟩
theorem c567tl_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tl.values = true := by
  decide +kernel
theorem c567tr_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tr.values = true := by
  decide +kernel
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c567tl c567tr (by decide +kernel) c567tl_closed c567tr_closed
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 16702775467
noncomputable def c568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30c80f233fbc31000003c00c4c0d
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c568t⟩
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  decide +kernel
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 20542775467
noncomputable def c569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c4331fcc403100003c000f3c31
noncomputable def c569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfe3ff8f323034f0d30c80f2
noncomputable def c569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c569tl c569tr
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c569t⟩
theorem c569tl_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tl.values = true := by
  decide +kernel
theorem c569tr_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tr.values = true := by
  decide +kernel
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c569tl c569tr (by decide +kernel) c569tl_closed c569tr_closed
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 21822775467
noncomputable def c570tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c4f3cfcf003130f3c3c000030000f033c
noncomputable def c570tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd3c37f0d3334c0df3c43f1ffc7c0d
noncomputable def c570tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c570tll c570tlr
noncomputable def c570trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2fcc80f233cbc323f37fcd30c8f32
noncomputable def c570trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffff83ff3fffcfe3fcbff233f8ffe
noncomputable def c570tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c570trl c570trr
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c570t⟩
theorem c570tll_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tll.values = true := by
  decide +kernel
theorem c570tlr_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tlr.values = true := by
  decide +kernel
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c570tll c570tlr (by decide +kernel) c570tll_closed c570tlr_closed
theorem c570trl_closed : every (GhostNGram.checkLocal c570M c570S 1) c570trl.values = true := by
  decide +kernel
theorem c570trr_closed : every (GhostNGram.checkLocal c570M c570S 1) c570trr.values = true := by
  decide +kernel
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c570trl c570trr (by decide +kernel) c570trl_closed c570trr_closed
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 23102775467
noncomputable def c571tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x34582b64a6b6e4a570dadd9295ca6b764a570001d90d1c0000000800000228d1c0006e43470dadb9295c
noncomputable def c571tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0xa6b00ea6729ac02a99c36b00ea672ba5f8ab6400d260ad92ba4982b6400d7e2ad90dac02a99c
noncomputable def c571tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 187440835428) c571tlll c571tllr
noncomputable def c571tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x725b9136b9c000e2500715b9136b9c000a15a550001404000008501351000242401c008a15
noncomputable def c571tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0xa5975f89d6965b7e27535975f89d696402606d35900581b696401606d35900981b4d65b7e275
noncomputable def c571tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 502752333) c571tlrl c571tlrr
noncomputable def c571tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 177234511105) c571tll c571tlr
noncomputable def c571trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0xae900054eaba400112a00d00244a8001b4c702ad725b91f6b5df7647d0000851c08001d4c702
noncomputable def c571trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0xa6b6df5e2a9ac02678236b6df5e2a9ac01678200d0096d1aba4015b5636b0059e08dac026782
noncomputable def c571trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 187435146054) c571trll c571trlr
noncomputable def c571trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0xd6df76b8035f75992ae97dd664803496d992a6b75f5e2803456d992ae915b664aba496d992
noncomputable def c571trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0xa6b7dd7e9e9ac56dfa736b7dd7e9c001f7533700d75f76baba5d7ddae00025b4cdcdac56dfa7
noncomputable def c571trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 187463884206) c571trrl c571trrr
noncomputable def c571tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 58751178634) c571trl c571trr
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 186232792189) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 2 6 0x75f6df7dd25b15b009005002000), (unpackWindows 5 2 6 0xa6b36bae900d000), c571t⟩
theorem c571tlll_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tlll.values = true := by
  decide +kernel
theorem c571tllr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tllr.values = true := by
  decide +kernel
theorem c571tll_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 187440835428) c571tlll c571tllr (by decide +kernel) c571tlll_closed c571tllr_closed
theorem c571tlrl_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tlrl.values = true := by
  decide +kernel
theorem c571tlrr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tlrr.values = true := by
  decide +kernel
theorem c571tlr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 502752333) c571tlrl c571tlrr (by decide +kernel) c571tlrl_closed c571tlrr_closed
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 177234511105) c571tll c571tlr (by decide +kernel) c571tll_closed c571tlr_closed
theorem c571trll_closed : every (GhostNGram.checkLocal c571M c571S 1) c571trll.values = true := by
  decide +kernel
theorem c571trlr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571trlr.values = true := by
  decide +kernel
theorem c571trl_closed : every (GhostNGram.checkLocal c571M c571S 1) c571trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 187435146054) c571trll c571trlr (by decide +kernel) c571trll_closed c571trlr_closed
theorem c571trrl_closed : every (GhostNGram.checkLocal c571M c571S 1) c571trrl.values = true := by
  decide +kernel
theorem c571trrr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571trrr.values = true := by
  decide +kernel
theorem c571trr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 187463884206) c571trrl c571trrr (by decide +kernel) c571trrl_closed c571trrr_closed
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 58751178634) c571trl c571trr (by decide +kernel) c571trl_closed c571trr_closed
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 186232792189) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 85175487
noncomputable def c572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030338c033c34f3130340f200c70c000f03000003000cc00c31
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c572t⟩
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 1) c572t.values = true := by
  decide +kernel
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 88375487
noncomputable def c573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030338c033c34f3130340f230c403c00c73000003000c300331
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c573t⟩
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  decide +kernel
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 94775487
noncomputable def c574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c403c00c40c00003000cc030c0
noncomputable def c574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0cc030c0c0f23cc4c0d3c340ce
noncomputable def c574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c574tl c574tr
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c574t⟩
theorem c574tl_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tl.values = true := by
  decide +kernel
theorem c574tr_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tr.values = true := by
  decide +kernel
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c574tl c574tr (by decide +kernel) c574tl_closed c574tr_closed
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 117175487
noncomputable def c575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc73c000f30c00003000cc003c0
noncomputable def c575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c0fe300cf0d0cc4f3130340f2
noncomputable def c575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c575tl c575tr
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c575t⟩
theorem c575tl_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tl.values = true := by
  decide +kernel
theorem c575tr_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tr.values = true := by
  decide +kernel
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c575tl c575tr (by decide +kernel) c575tl_closed c575tr_closed
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 123575487
noncomputable def c576tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cdcc0c4300d000c4f33cfccf030310ccf3c03c00cf0003c00000c000300f3333c
noncomputable def c576tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0c30c30cf0c30c00cc0fef03fb3003fcfcb33f23cfc803f2fc33400f20cfc800fe
noncomputable def c576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c576tl c576tr
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c576t⟩
theorem c576tl_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tl.values = true := by
  decide +kernel
theorem c576tr_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tr.values = true := by
  decide +kernel
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 2) c576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c576tl c576tr (by decide +kernel) c576tl_closed c576tr_closed
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 222775487
noncomputable def c577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0dc0cb03130c4c0d30f3c3c000003cc0f0031
noncomputable def c577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf03fc0fc030c0f303033b0cec3c8cf2f3c8c03
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c577t⟩
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tl.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tr.values = true := by
  decide +kernel
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 245175487
noncomputable def c578tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f1cffc73031cf0c73f310ff00003c000000c000cf000031
noncomputable def c578tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30030f00cc0fe333f8cffe330c8cf320f0340f0d300c800f2
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c578t⟩
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tl.values = true := by
  decide +kernel
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tr.values = true := by
  decide +kernel
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 2) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 254775487
noncomputable def c579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0dc0cb03130c4c0d30f3c3c000003cc0f0031
noncomputable def c579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3ff0fc030f0f3c303fb0fec3c8cf2f3c8c03
noncomputable def c579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c579tl c579tr
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c579t⟩
theorem c579tl_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tl.values = true := by
  decide +kernel
theorem c579tr_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tr.values = true := by
  decide +kernel
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c579tl c579tr (by decide +kernel) c579tl_closed c579tr_closed
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 705975487
noncomputable def c580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3330340f200f0000f000031
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c580t⟩
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  decide +kernel
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 6145975487
noncomputable def c581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d00c4c0d0c3403c0000cc03f000fc
noncomputable def c581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3f3f3303cf33c0ccc33cccf0f3
noncomputable def c581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c581tl c581tr
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c581t⟩
theorem c581tl_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tl.values = true := by
  decide +kernel
theorem c581tr_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tr.values = true := by
  decide +kernel
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c581tl c581tr (by decide +kernel) c581tl_closed c581tr_closed
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 15105975487
noncomputable def c582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f30340f230cc0fc0003c0000f0031
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c582t⟩
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  decide +kernel
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 555575587
noncomputable def c583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff80c333f80f2f0fbcfef0c8cf13034031000003cf0c4332
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c583t⟩
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  decide +kernel
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 18625975587
noncomputable def c584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcc3ff0cc0f3f0ffc0d00c4c0d30f0000f00003cf0f00f2
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c584t⟩
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  decide +kernel
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 837175587
noncomputable def c585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0f230380ce00c4c31000300000f0c0d
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c585t⟩
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  decide +kernel
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 869175587
noncomputable def c586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0f230f80310003c0000f0c0d
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c586t⟩
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  decide +kernel
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 3457975587
noncomputable def c587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f033ccf2f0340f203cf0310034c3c000003c00c4c0d
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c587t⟩
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  decide +kernel
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 14977975587
noncomputable def c588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f203cc0310003c0000f0c0d
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c588t⟩
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  decide +kernel
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 21198791207
noncomputable def c589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x34c310cc4f310300cc00000c003c00031
noncomputable def c589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc0330ccc03f03c800e0c34f0d00c80ce
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c589t⟩
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tl.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tr.values = true := by
  decide +kernel
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 8542791207
noncomputable def c590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cfce00cc00e3cc80f23338f0dffc4c0dfcc400000c7c31f3c4c32
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c590t⟩
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  decide +kernel
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 21342791207
noncomputable def c591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dfcc7cf1ffc7c3100000c000c4331
noncomputable def c591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcfce00cc00e30c8f3203c8cce
noncomputable def c591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c591tl c591tr
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c591t⟩
theorem c591tl_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tl.values = true := by
  decide +kernel
theorem c591tr_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tr.values = true := by
  decide +kernel
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c591tl c591tr (by decide +kernel) c591tl_closed c591tr_closed
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 1061191287
noncomputable def c592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf310034f0c00c4c313300fc00000c003c00c0c
noncomputable def c592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf033cccf0f303c803e0c34f0d00c80fe
noncomputable def c592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c592tl c592tr
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c592t⟩
theorem c592tl_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tl.values = true := by
  decide +kernel
theorem c592tr_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tr.values = true := by
  decide +kernel
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c592tl c592tr (by decide +kernel) c592tl_closed c592tr_closed
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 1125191487
noncomputable def c593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x34c0d00c4c313cc4fc030f0f000000c003300f3c
noncomputable def c593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff303fbc33fccc0f200f8fcd3c34ccd00c833e
noncomputable def c593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c593tl c593tr
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c593t⟩
theorem c593tl_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tl.values = true := by
  decide +kernel
theorem c593tr_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tr.values = true := by
  decide +kernel
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c593tl c593tr (by decide +kernel) c593tl_closed c593tr_closed
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 21870791207
noncomputable def c594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd3fc4c0d0334c31000300000c4cf1
noncomputable def c594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fc3fe03c803e03f8c03
noncomputable def c594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c594tl c594tr
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c594t⟩
theorem c594tl_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tl.values = true := by
  decide +kernel
theorem c594tr_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tr.values = true := by
  decide +kernel
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 1) c594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c594tl c594tr (by decide +kernel) c594tl_closed c594tr_closed
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 750791207
noncomputable def c595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3303c803e00c4000f000c0d
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c595t⟩
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  decide +kernel
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 1070791427
noncomputable def c596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3330340f200f80fc0003c0030f0031
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c596t⟩
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  decide +kernel
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 126791427
noncomputable def c597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c0fe030c0f2303403200f8c3103f003100f00003003c0030f000d
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c597t⟩
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  decide +kernel
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 766791267
noncomputable def c598tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00cb30310c034c0323c333f0cc00000300cfc0300031
noncomputable def c598tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfcff0f30cfccf3f3f03f800f3000fbc03e303f8f0f3
noncomputable def c598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c598tl c598tr
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c598t⟩
theorem c598tl_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tl.values = true := by
  decide +kernel
theorem c598tr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tr.values = true := by
  decide +kernel
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 2) c598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c598tl c598tr (by decide +kernel) c598tl_closed c598tr_closed
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 766791427
noncomputable def c599t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0f200f80310003c0030f0c0d
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c599t⟩
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 1) c599t.values = true := by
  decide +kernel
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 15038791207
noncomputable def c600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc03e03ccc0d0003c0000c40f2
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c600t⟩
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  decide +kernel
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 3877199427
noncomputable def c601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03203c80fe00c4c310003c0030f0c0d
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c601t⟩
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  decide +kernel
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 10277199227
noncomputable def c602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03203c80fe00c4c3100030003030c0d
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c602t⟩
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  decide +kernel
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 10277199427
noncomputable def c603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03203c80fe00c4c310003c0030f0c0d
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c603t⟩
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 1) c603t.values = true := by
  decide +kernel
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 15397199427
noncomputable def c604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30340f203f80310003c0030f0c31
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c604t⟩
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  decide +kernel
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 16661199227
noncomputable def c605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c4331fcc430c00000c00f00031
noncomputable def c605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccce3f38f323034f0d30c80f2
noncomputable def c605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c605tl c605tr
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c605t⟩
theorem c605tl_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tl.values = true := by
  decide +kernel
theorem c605tr_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tr.values = true := by
  decide +kernel
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c605tl c605tr (by decide +kernel) c605tl_closed c605tr_closed
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 16661199247
noncomputable def c606tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cbc323334c0df037ccd03c4031f0c4f0c000030cfc330f1
noncomputable def c606tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3f00fcc3f0cffff233383f233cbcf23fcbcce
noncomputable def c606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c606tl c606tr
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c606t⟩
theorem c606tl_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tl.values = true := by
  decide +kernel
theorem c606tr_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tr.values = true := by
  decide +kernel
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c606tl c606tr (by decide +kernel) c606tl_closed c606tr_closed
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 16661199267
noncomputable def c607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30c80f2333bc31000030c00c4c0d
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c607t⟩
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  decide +kernel
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 16661199327
noncomputable def c608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3338fce3cc8f0d30c80f2ffc7f31f3c4031000030cf0c4c0d
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c608t⟩
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  decide +kernel
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 16661199347
noncomputable def c609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3338fce3cc8f0d30c80f2ffc7f31f3c4031000030cf0c4c0d
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c609t⟩
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  decide +kernel
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 16661199367
noncomputable def c610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc4f31fcc7cf100c4c3100003000c33c31
noncomputable def c610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0338cce3f38f323c3403230c80f2
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c610t⟩
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tl.values = true := by
  decide +kernel
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tr.values = true := by
  decide +kernel
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 1) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 16661199447
noncomputable def c611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1fcc4cf1f3c403100003000cf3c31
noncomputable def c611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33383ce3f38f323034f0d30c80f2
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c611t⟩
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tl.values = true := by
  decide +kernel
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tr.values = true := by
  decide +kernel
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 1) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 16661199467
noncomputable def c612tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f0c4c0df037f3c000033c3cf0031
noncomputable def c612tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fccce03c8cf2f3cbcce
noncomputable def c612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c612tl c612tr
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c612t⟩
theorem c612tl_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tl.values = true := by
  decide +kernel
theorem c612tr_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tr.values = true := by
  decide +kernel
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 1) c612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c612tl c612tr (by decide +kernel) c612tl_closed c612tr_closed
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 16661199527
noncomputable def c613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c4331fcc403100000c00cf3c31
noncomputable def c613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccce3f38f323034f0d30c80f2
noncomputable def c613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c613tl c613tr
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c613t⟩
theorem c613tl_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tl.values = true := by
  decide +kernel
theorem c613tr_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tr.values = true := by
  decide +kernel
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c613tl c613tr (by decide +kernel) c613tl_closed c613tr_closed
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 16661199567
noncomputable def c614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3338fce3cc8f0d30c80f2ffc7f31f3c4031000033cf0c4c0d
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c614t⟩
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 1) c614t.values = true := by
  decide +kernel
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 17048399207
noncomputable def c615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfce000c0f230c8f32333830dffc4c0dfcc400000c7c31f3c4f0d
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c615t⟩
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  decide +kernel
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 17688399207
noncomputable def c616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dfcc7cf1ffc7c3100000c000c4331
noncomputable def c616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfce00cc0f23c34c323cc8cce
noncomputable def c616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c616tl c616tr
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c616t⟩
theorem c616tl_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tl.values = true := by
  decide +kernel
theorem c616tr_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tr.values = true := by
  decide +kernel
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 1) c616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c616tl c616tr (by decide +kernel) c616tl_closed c616tr_closed
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 16670799207
noncomputable def c617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf230cbc3203c8c0d0000031f0c7c0d
noncomputable def c617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f333bcce00ffc3f
noncomputable def c617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c617tl c617tr
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c617t⟩
theorem c617tl_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tl.values = true := by
  decide +kernel
theorem c617tr_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tr.values = true := by
  decide +kernel
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 1) c617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c617tl c617tr (by decide +kernel) c617tl_closed c617tr_closed
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 16677199327
noncomputable def c618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe00fcc0d30c80f2f030031000000c3033c31
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c618t⟩
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  decide +kernel
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 16677199347
noncomputable def c619t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30c80f233fbc310003c0c00c4c0d
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c619t⟩
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 1) c619t.values = true := by
  decide +kernel
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 16677199367
noncomputable def c620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe00fcc3203c8c3e00c7c310003c00f030c0d
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c620t⟩
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 1) c620t.values = true := by
  decide +kernel
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 16677199427
noncomputable def c621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3f33fbc3203cbcfef037c313037c3c0003c0000c4c32
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c621t⟩
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 1) c621t.values = true := by
  decide +kernel
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 16677199527
noncomputable def c622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31f0c43fc3ff3ffcfcf0cfc00003c0f0f3cfc
noncomputable def c622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe00fcf3203c8cfe3034f0dfcc7cf1ffc4c32
noncomputable def c622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c622tl c622tr
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c622t⟩
theorem c622tl_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tl.values = true := by
  decide +kernel
theorem c622tr_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tr.values = true := by
  decide +kernel
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 1) c622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c622tl c622tr (by decide +kernel) c622tl_closed c622tr_closed
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 16677199547
noncomputable def c623tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8ccdf334c32f0c4c0d0003c3c00c7c0d
noncomputable def c623tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ff3f803f33cbcf233f8c3f
noncomputable def c623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c623tl c623tr
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c623t⟩
theorem c623tl_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tl.values = true := by
  decide +kernel
theorem c623tr_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tr.values = true := by
  decide +kernel
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 1) c623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c623tl c623tr (by decide +kernel) c623tl_closed c623tr_closed
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 16677199587
noncomputable def c624tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323037c0d30c80310003c00f0f3c31
noncomputable def c624tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fc03ff0f8cfef3f8c3f
noncomputable def c624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c624tl c624tr
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c624t⟩
theorem c624tl_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tl.values = true := by
  decide +kernel
theorem c624tr_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tr.values = true := by
  decide +kernel
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 1) c624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c624tl c624tr (by decide +kernel) c624tl_closed c624tr_closed
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 16693199227
noncomputable def c625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe00fcc0d30c80f20f30031000000c0333c31
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c625t⟩
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 1) c625t.values = true := by
  decide +kernel
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 16693199267
noncomputable def c626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10cc7f31f3c403100003c00f33c31
noncomputable def c626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33f83fe3ff80f23c34c323cc80fe
noncomputable def c626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c626tl c626tr
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c626t⟩
theorem c626tl_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tl.values = true := by
  decide +kernel
theorem c626tr_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tr.values = true := by
  decide +kernel
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 1) c626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c626tl c626tr (by decide +kernel) c626tl_closed c626tr_closed
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 16693199287
noncomputable def c627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff03c8c3e33fbc3130343cc00000cc00c4c32
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c627t⟩
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 1) c627t.values = true := by
  decide +kernel
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 16693199327
noncomputable def c628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccfe3ff8f323c34c3203cbff1fcc7cf100c40000c003ccf0c4c0d
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c628t⟩
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 1) c628t.values = true := by
  decide +kernel
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 16693199347
noncomputable def c629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccfe3ff8f323c34c3203cbff1fcc7cf1f0c40000f300310cc4c0d
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c629t⟩
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 1) c629t.values = true := by
  decide +kernel
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 16693199367
noncomputable def c630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc7f3133c7cf100c7c3100003c00f30331
noncomputable def c630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccfe0ff8ffe0cc8f323034f0d30c80f2
noncomputable def c630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c630tl c630tr
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c630t⟩
theorem c630tl_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tl.values = true := by
  decide +kernel
theorem c630tr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tr.values = true := by
  decide +kernel
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 1) c630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c630tl c630tr (by decide +kernel) c630tl_closed c630tr_closed
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 16693199427
noncomputable def c631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c4ffcfff003133f3cfc0003c00f0f03fc
noncomputable def c631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff3f803f30fc0f2f034c32f0c8cfe
noncomputable def c631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c631tl c631tr
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c631t⟩
theorem c631tl_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tl.values = true := by
  decide +kernel
theorem c631tr_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tr.values = true := by
  decide +kernel
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 1) c631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c631tl c631tr (by decide +kernel) c631tl_closed c631tr_closed
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 16693199447
noncomputable def c632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd30c8c0df034ccdfff003100003fc3ff3c31
noncomputable def c632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33f33fbcfe03c8cf2f3c803f
noncomputable def c632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c632tl c632tr
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c632t⟩
theorem c632tl_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tl.values = true := by
  decide +kernel
theorem c632tr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tr.values = true := by
  decide +kernel
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c632tl c632tr (by decide +kernel) c632tl_closed c632tr_closed
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 16693199467
noncomputable def c633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30c80f233fbc3100003fc00c4c0d
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c633t⟩
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 1) c633t.values = true := by
  decide +kernel
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 16693199487
noncomputable def c634tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dfff0031f0c43fc0000cfcf3f0ffc
noncomputable def c634tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff00ffc3f33fccfef0c80f2f0fbcfe
noncomputable def c634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c634tl c634tr
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c634t⟩
theorem c634tl_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tl.values = true := by
  decide +kernel
theorem c634tr_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tr.values = true := by
  decide +kernel
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 1) c634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c634tl c634tr (by decide +kernel) c634tl_closed c634tr_closed
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 16693199527
noncomputable def c635tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c4331fcc403100003c00ff3c31
noncomputable def c635tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccfe3ff8f323034f0d30c80f2
noncomputable def c635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c635tl c635tr
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c635t⟩
theorem c635tl_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tl.values = true := by
  decide +kernel
theorem c635tr_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tr.values = true := by
  decide +kernel
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 1) c635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c635tl c635tr (by decide +kernel) c635tl_closed c635tr_closed
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part077
