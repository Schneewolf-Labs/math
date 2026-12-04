import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part200
noncomputable def c2276M : Machine 4 := unpackMachine4 2230247397
noncomputable def c2276tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3300cc3303ccc3c03f000c303003c33f0
noncomputable def c2276tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe3fc7ff10fcbcf1ff300f133c43f1
noncomputable def c2276tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c2276tll c2276tlr
noncomputable def c2276trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3fccccf3f3cc333fff8c33f0ccf33
noncomputable def c2276trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cf0fffcfc0f0c3ff0f
noncomputable def c2276tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2276trl c2276trr
noncomputable def c2276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2276tl c2276tr
noncomputable def c2276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2276t⟩
theorem c2276tll_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276tll.values = true := by
  decide +kernel
theorem c2276tlr_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276tlr.values = true := by
  decide +kernel
theorem c2276tl_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c2276tll c2276tlr (by decide +kernel) c2276tll_closed c2276tlr_closed
theorem c2276trl_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276trl.values = true := by
  decide +kernel
theorem c2276trr_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276trr.values = true := by
  decide +kernel
theorem c2276tr_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2276trl c2276trr (by decide +kernel) c2276trl_closed c2276trr_closed
theorem c2276t_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2276tl c2276tr (by decide +kernel) c2276tl_closed c2276tr_closed
noncomputable def c2276 : VerifiedNonhalting4 := ⟨c2276M,
  GhostNGram.check_neverHalts c2276M c2276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2276t_closed)⟩
noncomputable def c2277M : Machine 4 := unpackMachine4 2179055437
noncomputable def c2277tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3cf0f003c00c0c30f0c303c
noncomputable def c2277tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7ffc03c73fc33f3cfc0ff0ffc
noncomputable def c2277tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c2277tll c2277tlr
noncomputable def c2277trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccff2ffc83f2c334ccdf3373f2
noncomputable def c2277trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf3fcfff3333c3cf
noncomputable def c2277tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2277trl c2277trr
noncomputable def c2277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2277tl c2277tr
noncomputable def c2277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2277t⟩
theorem c2277tll_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277tll.values = true := by
  decide +kernel
theorem c2277tlr_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277tlr.values = true := by
  decide +kernel
theorem c2277tl_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c2277tll c2277tlr (by decide +kernel) c2277tll_closed c2277tlr_closed
theorem c2277trl_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277trl.values = true := by
  decide +kernel
theorem c2277trr_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277trr.values = true := by
  decide +kernel
theorem c2277tr_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2277trl c2277trr (by decide +kernel) c2277trl_closed c2277trr_closed
theorem c2277t_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2277tl c2277tr (by decide +kernel) c2277tl_closed c2277tr_closed
noncomputable def c2277 : VerifiedNonhalting4 := ⟨c2277M,
  GhostNGram.check_neverHalts c2277M c2277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2277t_closed)⟩
noncomputable def c2278M : Machine 4 := unpackMachine4 2179063437
noncomputable def c2278tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfcf0f00fcc3f303c00c0c30f0c0c3c
noncomputable def c2278tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300d03c70f10037ffc0ff33fc3ff0031
noncomputable def c2278tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2278tll c2278tlr
noncomputable def c2278trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff20fcb3f23fc80f2c334ccdf3370f2
noncomputable def c2278trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccfcfccff3ffcfccf
noncomputable def c2278tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c2278trl c2278trr
noncomputable def c2278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2278tl c2278tr
noncomputable def c2278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2278t⟩
theorem c2278tll_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tll.values = true := by
  decide +kernel
theorem c2278tlr_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tlr.values = true := by
  decide +kernel
theorem c2278tl_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2278tll c2278tlr (by decide +kernel) c2278tll_closed c2278tlr_closed
theorem c2278trl_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278trl.values = true := by
  decide +kernel
theorem c2278trr_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278trr.values = true := by
  decide +kernel
theorem c2278tr_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c2278trl c2278trr (by decide +kernel) c2278trl_closed c2278trr_closed
theorem c2278t_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2278tl c2278tr (by decide +kernel) c2278tl_closed c2278tr_closed
noncomputable def c2278 : VerifiedNonhalting4 := ⟨c2278M,
  GhostNGram.check_neverHalts c2278M c2278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2278t_closed)⟩
noncomputable def c2279M : Machine 4 := unpackMachine4 2179079437
noncomputable def c2279tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfcf0f00fcc3f303c00c0c30f0c0c3c
noncomputable def c2279tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f10337ffc0ff33fc3ff00f1
noncomputable def c2279tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2279tll c2279tlr
noncomputable def c2279trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfccff2f3343f2cfcbff2
noncomputable def c2279trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf003f00f333c3cf
noncomputable def c2279tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2279trl c2279trr
noncomputable def c2279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2279tl c2279tr
noncomputable def c2279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2279t⟩
theorem c2279tll_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279tll.values = true := by
  decide +kernel
theorem c2279tlr_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279tlr.values = true := by
  decide +kernel
theorem c2279tl_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2279tll c2279tlr (by decide +kernel) c2279tll_closed c2279tlr_closed
theorem c2279trl_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279trl.values = true := by
  decide +kernel
theorem c2279trr_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279trr.values = true := by
  decide +kernel
theorem c2279tr_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2279trl c2279trr (by decide +kernel) c2279trl_closed c2279trr_closed
theorem c2279t_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2279tl c2279tr (by decide +kernel) c2279tl_closed c2279tr_closed
noncomputable def c2279 : VerifiedNonhalting4 := ⟨c2279M,
  GhostNGram.check_neverHalts c2279M c2279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2279t_closed)⟩
noncomputable def c2280M : Machine 4 := unpackMachine4 2179095437
noncomputable def c2280tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c00f300fcc33f3000cc03330000c0f030fc0c33330
noncomputable def c2280tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f0ff3c033f0ccfc33cf03c3c3f0f00f3c0fcf0
noncomputable def c2280tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209136) c2280tlll c2280tllr
noncomputable def c2280tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33c3c0f3f03c00cf3fff00ffc33ff03ffc3303c
noncomputable def c2280tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff3c0fcf33f3c3fcf00f3ccccf0f33cfccf0cf3c
noncomputable def c2280tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c2280tlrl c2280tlrr
noncomputable def c2280tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c2280tll c2280tlr
noncomputable def c2280trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333fc3f3f3fcfc30ff0ccfccc3f0f0fcfc3f33cfc
noncomputable def c2280trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cd003c40cf10c334fffcfcff0cffccfff3fffc
noncomputable def c2280trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62460) c2280trll c2280trlr
noncomputable def c2280trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3cd0cf3733cd3cf3403cdfc3340ccd33334c3cd
noncomputable def c2280trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf00fc80ff30cf3cffcd33f343fcdcff37ffcd
noncomputable def c2280trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c2280trrl c2280trrr
noncomputable def c2280tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c2280trl c2280trr
noncomputable def c2280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49404) c2280tl c2280tr
noncomputable def c2280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 6 3 2 0xfcfcc3300), c2280t⟩
theorem c2280tlll_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280tlll.values = true := by
  decide +kernel
theorem c2280tllr_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280tllr.values = true := by
  decide +kernel
theorem c2280tll_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209136) c2280tlll c2280tllr (by decide +kernel) c2280tlll_closed c2280tllr_closed
theorem c2280tlrl_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280tlrl.values = true := by
  decide +kernel
theorem c2280tlrr_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280tlrr.values = true := by
  decide +kernel
theorem c2280tlr_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c2280tlrl c2280tlrr (by decide +kernel) c2280tlrl_closed c2280tlrr_closed
theorem c2280tl_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c2280tll c2280tlr (by decide +kernel) c2280tll_closed c2280tlr_closed
theorem c2280trll_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280trll.values = true := by
  decide +kernel
theorem c2280trlr_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280trlr.values = true := by
  decide +kernel
theorem c2280trl_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62460) c2280trll c2280trlr (by decide +kernel) c2280trll_closed c2280trlr_closed
theorem c2280trrl_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280trrl.values = true := by
  decide +kernel
theorem c2280trrr_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280trrr.values = true := by
  decide +kernel
theorem c2280trr_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c2280trrl c2280trrr (by decide +kernel) c2280trrl_closed c2280trrr_closed
theorem c2280tr_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c2280trl c2280trr (by decide +kernel) c2280trl_closed c2280trr_closed
theorem c2280t_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49404) c2280tl c2280tr (by decide +kernel) c2280tl_closed c2280tr_closed
noncomputable def c2280 : VerifiedNonhalting4 := ⟨c2280M,
  GhostNGram.check_neverHalts c2280M c2280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2280t_closed)⟩
noncomputable def c2281M : Machine 4 := unpackMachine4 2179135437
noncomputable def c2281tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f3c3c03f303c00c0c30f0c0c3c
noncomputable def c2281tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f1c3c4ffcf3f03fccff3ffc
noncomputable def c2281tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c2281tll c2281tlr
noncomputable def c2281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccfffccccf0f3f3f3ffc83f3cfc8cfdf3f43f23fc8ff3
noncomputable def c2281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2281tl c2281tr
noncomputable def c2281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2281t⟩
theorem c2281tll_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281tll.values = true := by
  decide +kernel
theorem c2281tlr_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281tlr.values = true := by
  decide +kernel
theorem c2281tl_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c2281tll c2281tlr (by decide +kernel) c2281tll_closed c2281tlr_closed
theorem c2281tr_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281tr.values = true := by
  decide +kernel
theorem c2281t_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2281tl c2281tr (by decide +kernel) c2281tl_closed c2281tr_closed
noncomputable def c2281 : VerifiedNonhalting4 := ⟨c2281M,
  GhostNGram.check_neverHalts c2281M c2281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2281t_closed)⟩
noncomputable def c2282M : Machine 4 := unpackMachine4 2179175437
noncomputable def c2282tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3f003fc0c3f330fc3c3f0f03cfc0f3f030000c0f030cc0f0c0fc
noncomputable def c2282tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc33cf3c3f7f0fd00fc800f10c3f4f3fc0cff333fcfcff330fd
noncomputable def c2282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50172) c2282tl c2282tr
noncomputable def c2282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c2282t⟩
theorem c2282tl_closed : every (GhostNGram.checkLocal c2282M c2282S 2) c2282tl.values = true := by
  decide +kernel
theorem c2282tr_closed : every (GhostNGram.checkLocal c2282M c2282S 2) c2282tr.values = true := by
  decide +kernel
theorem c2282t_closed : every (GhostNGram.checkLocal c2282M c2282S 2) c2282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50172) c2282tl c2282tr (by decide +kernel) c2282tl_closed c2282tr_closed
noncomputable def c2282 : VerifiedNonhalting4 := ⟨c2282M,
  GhostNGram.check_neverHalts c2282M c2282S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2282t_closed)⟩
noncomputable def c2283M : Machine 4 := unpackMachine4 2179199437
noncomputable def c2283tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f3c3c03f303c00c0c30f0c0c3c
noncomputable def c2283tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f1c3c4ffcf3f03fccff3ffc
noncomputable def c2283tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c2283tll c2283tlr
noncomputable def c2283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccfffccccf0f3f3f3ffc83f3cfc8cfdf3f43f23fc8ff3
noncomputable def c2283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2283tl c2283tr
noncomputable def c2283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2283t⟩
theorem c2283tll_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283tll.values = true := by
  decide +kernel
theorem c2283tlr_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283tlr.values = true := by
  decide +kernel
theorem c2283tl_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c2283tll c2283tlr (by decide +kernel) c2283tll_closed c2283tlr_closed
theorem c2283tr_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283tr.values = true := by
  decide +kernel
theorem c2283t_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2283tl c2283tr (by decide +kernel) c2283tl_closed c2283tr_closed
noncomputable def c2283 : VerifiedNonhalting4 := ⟨c2283M,
  GhostNGram.check_neverHalts c2283M c2283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2283t_closed)⟩
noncomputable def c2284M : Machine 4 := unpackMachine4 2179063457
noncomputable def c2284tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0fcb03f230fcb30f2cc03430f200fcb00f1300c400f1303f00030003f300fcf03f0300d
noncomputable def c2284tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3cfccf3cf3cff0f3f03cf30f3c33cffffcf3ff33ffcfcff3c3fcccff30ffcc03cf
noncomputable def c2284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c2284tl c2284tr
noncomputable def c2284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2284t⟩
theorem c2284tl_closed : every (GhostNGram.checkLocal c2284M c2284S 2) c2284tl.values = true := by
  decide +kernel
theorem c2284tr_closed : every (GhostNGram.checkLocal c2284M c2284S 2) c2284tr.values = true := by
  decide +kernel
theorem c2284t_closed : every (GhostNGram.checkLocal c2284M c2284S 2) c2284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c2284tl c2284tr (by decide +kernel) c2284tl_closed c2284tr_closed
noncomputable def c2284 : VerifiedNonhalting4 := ⟨c2284M,
  GhostNGram.check_neverHalts c2284M c2284S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2284t_closed)⟩
noncomputable def c2285M : Machine 4 := unpackMachine4 2179079457
noncomputable def c2285t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30cf3f30333c0cff033cc03403f2000c0c0fc003c4c033
noncomputable def c2285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c2285t⟩
theorem c2285t_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285t.values = true := by
  decide +kernel
noncomputable def c2285 : VerifiedNonhalting4 := ⟨c2285M,
  GhostNGram.check_neverHalts c2285M c2285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2285t_closed)⟩
noncomputable def c2286M : Machine 4 := unpackMachine4 2179119457
noncomputable def c2286tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fcc0fc00ff0c3fc300f0000c30030003c003f0
noncomputable def c2286tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff100fc4c3f103fc400f130ff00ffc33ff0c0f1
noncomputable def c2286tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c2286tll c2286tlr
noncomputable def c2286trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff2cff3403f20cfcb33cd0c33730cd0cf343fcd
noncomputable def c2286trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf33c3c33cf03f3cc30f03fccc00f00c3c0f0f
noncomputable def c2286tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c2286trl c2286trr
noncomputable def c2286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c2286tl c2286tr
noncomputable def c2286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2286t⟩
theorem c2286tll_closed : every (GhostNGram.checkLocal c2286M c2286S 2) c2286tll.values = true := by
  decide +kernel
theorem c2286tlr_closed : every (GhostNGram.checkLocal c2286M c2286S 2) c2286tlr.values = true := by
  decide +kernel
theorem c2286tl_closed : every (GhostNGram.checkLocal c2286M c2286S 2) c2286tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c2286tll c2286tlr (by decide +kernel) c2286tll_closed c2286tlr_closed
theorem c2286trl_closed : every (GhostNGram.checkLocal c2286M c2286S 2) c2286trl.values = true := by
  decide +kernel
theorem c2286trr_closed : every (GhostNGram.checkLocal c2286M c2286S 2) c2286trr.values = true := by
  decide +kernel
theorem c2286tr_closed : every (GhostNGram.checkLocal c2286M c2286S 2) c2286tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c2286trl c2286trr (by decide +kernel) c2286trl_closed c2286trr_closed
theorem c2286t_closed : every (GhostNGram.checkLocal c2286M c2286S 2) c2286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c2286tl c2286tr (by decide +kernel) c2286tl_closed c2286tr_closed
noncomputable def c2286 : VerifiedNonhalting4 := ⟨c2286M,
  GhostNGram.check_neverHalts c2286M c2286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2286t_closed)⟩
noncomputable def c2287M : Machine 4 := unpackMachine4 2179159457
noncomputable def c2287t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf3c0cff03303fcf303d000c0c0fc003c403f2
noncomputable def c2287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c2287t⟩
theorem c2287t_closed : every (GhostNGram.checkLocal c2287M c2287S 2) c2287t.values = true := by
  decide +kernel
noncomputable def c2287 : VerifiedNonhalting4 := ⟨c2287M,
  GhostNGram.check_neverHalts c2287M c2287S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2287t_closed)⟩
noncomputable def c2288M : Machine 4 := unpackMachine4 2179175457
noncomputable def c2288t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0x33cf00fc80ff3003c40030303f3303d
noncomputable def c2288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2288t⟩
theorem c2288t_closed : every (GhostNGram.checkLocal c2288M c2288S 2) c2288t.values = true := by
  decide +kernel
noncomputable def c2288 : VerifiedNonhalting4 := ⟨c2288M,
  GhostNGram.check_neverHalts c2288M c2288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2288t_closed)⟩
noncomputable def c2289M : Machine 4 := unpackMachine4 2185447477
noncomputable def c2289tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc03bc3f20c03b03f2cc3c803f230fcb00f1300c400f1303f00030003f300fcf03f030f2
noncomputable def c2289tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3cfccf3cf3cff0f3f03cf30f3c33cffffcf3ff33ffcfcff3c3fcccff30ffcc03cf
noncomputable def c2289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c2289tl c2289tr
noncomputable def c2289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2289t⟩
theorem c2289tl_closed : every (GhostNGram.checkLocal c2289M c2289S 2) c2289tl.values = true := by
  decide +kernel
theorem c2289tr_closed : every (GhostNGram.checkLocal c2289M c2289S 2) c2289tr.values = true := by
  decide +kernel
theorem c2289t_closed : every (GhostNGram.checkLocal c2289M c2289S 2) c2289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c2289tl c2289tr (by decide +kernel) c2289tl_closed c2289tr_closed
noncomputable def c2289 : VerifiedNonhalting4 := ⟨c2289M,
  GhostNGram.check_neverHalts c2289M c2289S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2289t_closed)⟩
noncomputable def c2290M : Machine 4 := unpackMachine4 2198247477
noncomputable def c2290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc83f2cfc8c3203c70f133c83fc03f30fc0cf003000f303cccf33fc
noncomputable def c2290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33f0cf333c3cfffcf3f33fccfce3038cce0fcc0cf
noncomputable def c2290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2290tl c2290tr
noncomputable def c2290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2290t⟩
theorem c2290tl_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tl.values = true := by
  decide +kernel
theorem c2290tr_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tr.values = true := by
  decide +kernel
theorem c2290t_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2290tl c2290tr (by decide +kernel) c2290tl_closed c2290tr_closed
noncomputable def c2290 : VerifiedNonhalting4 := ⟨c2290M,
  GhostNGram.check_neverHalts c2290M c2290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2290t_closed)⟩
noncomputable def c2291M : Machine 4 := unpackMachine4 2230247477
noncomputable def c2291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcbff20fcb0f130cb3f2cff30fc0ff303c00c003c03f00f1
noncomputable def c2291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cccff33f3cf033cff3ffcc3f333f8ffecfcf0cf
noncomputable def c2291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2291tl c2291tr
noncomputable def c2291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2291t⟩
theorem c2291tl_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291tl.values = true := by
  decide +kernel
theorem c2291tr_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291tr.values = true := by
  decide +kernel
theorem c2291t_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2291tl c2291tr (by decide +kernel) c2291tl_closed c2291tr_closed
noncomputable def c2291 : VerifiedNonhalting4 := ⟨c2291M,
  GhostNGram.check_neverHalts c2291M c2291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2291t_closed)⟩
noncomputable def c2292M : Machine 4 := unpackMachine4 2233447497
noncomputable def c2292tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc80ff20ffc730f103fc73ff1003c4c3fc33ff0c03c000c0c030303f030f1
noncomputable def c2292tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcfcff3c33cfcc03f30cfccf3cf033fc0cccffe30ff80ffecc0cc0ff3
noncomputable def c2292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c2292tl c2292tr
noncomputable def c2292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c2292t⟩
theorem c2292tl_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292tl.values = true := by
  decide +kernel
theorem c2292tr_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292tr.values = true := by
  decide +kernel
theorem c2292t_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c2292tl c2292tr (by decide +kernel) c2292tl_closed c2292tr_closed
noncomputable def c2292 : VerifiedNonhalting4 := ⟨c2292M,
  GhostNGram.check_neverHalts c2292M c2292S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2292t_closed)⟩
noncomputable def c2293M : Machine 4 := unpackMachine4 2179055537
noncomputable def c2293t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3f3333c3cd03c43f10fc83fc03f30fc3fc003033c03f0c0f33fc
noncomputable def c2293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2293t⟩
theorem c2293t_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293t.values = true := by
  decide +kernel
noncomputable def c2293 : VerifiedNonhalting4 := ⟨c2293M,
  GhostNGram.check_neverHalts c2293M c2293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2293t_closed)⟩
noncomputable def c2294M : Machine 4 := unpackMachine4 2179063537
noncomputable def c2294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3f3333c0f203343cd0fc80f1cff0031c0f003033c0ff0c3f000d
noncomputable def c2294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2294t⟩
theorem c2294t_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294t.values = true := by
  decide +kernel
noncomputable def c2294 : VerifiedNonhalting4 := ⟨c2294M,
  GhostNGram.check_neverHalts c2294M c2294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2294t_closed)⟩
noncomputable def c2295M : Machine 4 := unpackMachine4 2179079537
noncomputable def c2295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff303c03f30fc0fc0ff000c00f033c003c
noncomputable def c2295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf033cccf0f3c3f203c43f10f343f3
noncomputable def c2295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c2295tl c2295tr
noncomputable def c2295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2295t⟩
theorem c2295tl_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295tl.values = true := by
  decide +kernel
theorem c2295tr_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295tr.values = true := by
  decide +kernel
theorem c2295t_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c2295tl c2295tr (by decide +kernel) c2295tl_closed c2295tr_closed
noncomputable def c2295 : VerifiedNonhalting4 := ⟨c2295M,
  GhostNGram.check_neverHalts c2295M c2295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2295t_closed)⟩
noncomputable def c2296M : Machine 4 := unpackMachine4 2179095537
noncomputable def c2296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0fc80f10f343f3c3f303cccf0cf000c03303fc33fc
noncomputable def c2296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2296t⟩
theorem c2296t_closed : every (GhostNGram.checkLocal c2296M c2296S 1) c2296t.values = true := by
  decide +kernel
noncomputable def c2296 : VerifiedNonhalting4 := ⟨c2296M,
  GhostNGram.check_neverHalts c2296M c2296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2296t_closed)⟩
noncomputable def c2297M : Machine 4 := unpackMachine4 2179103537
noncomputable def c2297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccf03c80f10f343f2cff333cc3f0ff000c0cf0c0f0331
noncomputable def c2297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2297t⟩
theorem c2297t_closed : every (GhostNGram.checkLocal c2297M c2297S 1) c2297t.values = true := by
  decide +kernel
noncomputable def c2297 : VerifiedNonhalting4 := ⟨c2297M,
  GhostNGram.check_neverHalts c2297M c2297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2297t_closed)⟩
noncomputable def c2298M : Machine 4 := unpackMachine4 2179119537
noncomputable def c2298tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c4cffcf3ff0c3fc303f3c0fcf0ff0fff003fc03ff00cfc000303c3c003f03cfc3c03c
noncomputable def c2298tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffcf3cf3c3fcf3c33c3ff303c3c33cf0cfcc0ff203ccc3fcd0cf340fcd00fc80ff3
noncomputable def c2298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2298tl c2298tr
noncomputable def c2298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2298t⟩
theorem c2298tl_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298tl.values = true := by
  decide +kernel
theorem c2298tr_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298tr.values = true := by
  decide +kernel
theorem c2298t_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2298tl c2298tr (by decide +kernel) c2298tl_closed c2298tr_closed
noncomputable def c2298 : VerifiedNonhalting4 := ⟨c2298M,
  GhostNGram.check_neverHalts c2298M c2298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2298t_closed)⟩
noncomputable def c2299M : Machine 4 := unpackMachine4 2179135537
noncomputable def c2299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff30fc33f0ff000c0cf00fc303c
noncomputable def c2299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3f3333c3fd3ff00f10fc43f2
noncomputable def c2299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c2299tl c2299tr
noncomputable def c2299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2299t⟩
theorem c2299tl_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299tl.values = true := by
  decide +kernel
theorem c2299tr_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299tr.values = true := by
  decide +kernel
theorem c2299t_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c2299tl c2299tr (by decide +kernel) c2299tl_closed c2299tr_closed
noncomputable def c2299 : VerifiedNonhalting4 := ⟨c2299M,
  GhostNGram.check_neverHalts c2299M c2299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2299t_closed)⟩
noncomputable def c2300M : Machine 4 := unpackMachine4 2179159537
noncomputable def c2300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf0ff43f20fcf0fccff0ff000c0cf0c0f00f1
noncomputable def c2300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2300t⟩
theorem c2300t_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300t.values = true := by
  decide +kernel
noncomputable def c2300 : VerifiedNonhalting4 := ⟨c2300M,
  GhostNGram.check_neverHalts c2300M c2300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2300t_closed)⟩
noncomputable def c2301M : Machine 4 := unpackMachine4 2179175537
noncomputable def c2301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0fc83f10ff43f3cff303cc3f03f000c0cf03fc00f1
noncomputable def c2301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2301t⟩
theorem c2301t_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301t.values = true := by
  decide +kernel
noncomputable def c2301 : VerifiedNonhalting4 := ⟨c2301M,
  GhostNGram.check_neverHalts c2301M c2301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2301t_closed)⟩
noncomputable def c2302M : Machine 4 := unpackMachine4 2179183537
noncomputable def c2302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c3f20fc43fd0fcf0fccff0ff000c0cf0c0f00f1
noncomputable def c2302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2302t⟩
theorem c2302t_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302t.values = true := by
  decide +kernel
noncomputable def c2302 : VerifiedNonhalting4 := ⟨c2302M,
  GhostNGram.check_neverHalts c2302M c2302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2302t_closed)⟩
noncomputable def c2303M : Machine 4 := unpackMachine4 2179191537
noncomputable def c2303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf0ff43f20fcf0fccff0ff000c0cf0c0f00f1
noncomputable def c2303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2303t⟩
theorem c2303t_closed : every (GhostNGram.checkLocal c2303M c2303S 1) c2303t.values = true := by
  decide +kernel
noncomputable def c2303 : VerifiedNonhalting4 := ⟨c2303M,
  GhostNGram.check_neverHalts c2303M c2303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2303t_closed)⟩
noncomputable def c2304M : Machine 4 := unpackMachine4 2179199537
noncomputable def c2304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf0ff43f20fcf0fccff0ff000c0cf0c0f00f1
noncomputable def c2304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2304t⟩
theorem c2304t_closed : every (GhostNGram.checkLocal c2304M c2304S 1) c2304t.values = true := by
  decide +kernel
noncomputable def c2304 : VerifiedNonhalting4 := ⟨c2304M,
  GhostNGram.check_neverHalts c2304M c2304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2304t_closed)⟩
noncomputable def c2305M : Machine 4 := unpackMachine4 2198247557
noncomputable def c2305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0f38ff10fc83f303c70fccff303c00c0330ccf0cf1
noncomputable def c2305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2305t⟩
theorem c2305t_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305t.values = true := by
  decide +kernel
noncomputable def c2305 : VerifiedNonhalting4 := ⟨c2305M,
  GhostNGram.check_neverHalts c2305M c2305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2305t_closed)⟩
noncomputable def c2306M : Machine 4 := unpackMachine4 2201447557
noncomputable def c2306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccf0fc8ff103c83ce03c73fc0cc733c00c303cc3f0cf1
noncomputable def c2306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2306t⟩
theorem c2306t_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306t.values = true := by
  decide +kernel
noncomputable def c2306 : VerifiedNonhalting4 := ⟨c2306M,
  GhostNGram.check_neverHalts c2306M c2306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2306t_closed)⟩
noncomputable def c2307M : Machine 4 := unpackMachine4 2230247557
noncomputable def c2307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0ff8ff10fc83f333c73fc03c703c00c03f0c3f03f1
noncomputable def c2307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2307t⟩
theorem c2307t_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307t.values = true := by
  decide +kernel
noncomputable def c2307 : VerifiedNonhalting4 := ⟨c2307M,
  GhostNGram.check_neverHalts c2307M c2307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2307t_closed)⟩
noncomputable def c2308M : Machine 4 := unpackMachine4 2233447557
noncomputable def c2308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c3fe3fc43f20fcc0f133c70fc00c303ccff03f1
noncomputable def c2308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2308t⟩
theorem c2308t_closed : every (GhostNGram.checkLocal c2308M c2308S 1) c2308t.values = true := by
  decide +kernel
noncomputable def c2308 : VerifiedNonhalting4 := ⟨c2308M,
  GhostNGram.check_neverHalts c2308M c2308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2308t_closed)⟩
noncomputable def c2309M : Machine 4 := unpackMachine4 2179047577
noncomputable def c2309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfcf0fcc3f23fc8ccf03c43fccff00fc00c303cc3f0cf2
noncomputable def c2309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2309t⟩
theorem c2309t_closed : every (GhostNGram.checkLocal c2309M c2309S 1) c2309t.values = true := by
  decide +kernel
noncomputable def c2309 : VerifiedNonhalting4 := ⟨c2309M,
  GhostNGram.check_neverHalts c2309M c2309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2309t_closed)⟩
noncomputable def c2310M : Machine 4 := unpackMachine4 2198247597
noncomputable def c2310tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ccfc003cc0f333000c30300cc30f0
noncomputable def c2310tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff133c7cf13fc73fc3cf3f3cc3f00f1
noncomputable def c2310tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c2310tll c2310tlr
noncomputable def c2310trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f3cc3f33fcc0f30f38fceff38cf3
noncomputable def c2310trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3c0cff03cf0ffc3cccf
noncomputable def c2310tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c2310trl c2310trr
noncomputable def c2310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2310tl c2310tr
noncomputable def c2310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2310t⟩
theorem c2310tll_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310tll.values = true := by
  decide +kernel
theorem c2310tlr_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310tlr.values = true := by
  decide +kernel
theorem c2310tl_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c2310tll c2310tlr (by decide +kernel) c2310tll_closed c2310tlr_closed
theorem c2310trl_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310trl.values = true := by
  decide +kernel
theorem c2310trr_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310trr.values = true := by
  decide +kernel
theorem c2310tr_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c2310trl c2310trr (by decide +kernel) c2310trl_closed c2310trr_closed
theorem c2310t_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2310tl c2310tr (by decide +kernel) c2310tl_closed c2310tr_closed
noncomputable def c2310 : VerifiedNonhalting4 := ⟨c2310M,
  GhostNGram.check_neverHalts c2310M c2310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2310t_closed)⟩
noncomputable def c2311M : Machine 4 := unpackMachine4 2230247597
noncomputable def c2311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c43f103c4ffcfff0cf10ff00fcc3f03f000c3030c0f33fc
noncomputable def c2311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33fc0f333c3cf3fcfcf30fcfffe0ff8ffe33cfff3
noncomputable def c2311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2311tl c2311tr
noncomputable def c2311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2311t⟩
theorem c2311tl_closed : every (GhostNGram.checkLocal c2311M c2311S 1) c2311tl.values = true := by
  decide +kernel
theorem c2311tr_closed : every (GhostNGram.checkLocal c2311M c2311S 1) c2311tr.values = true := by
  decide +kernel
theorem c2311t_closed : every (GhostNGram.checkLocal c2311M c2311S 1) c2311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2311tl c2311tr (by decide +kernel) c2311tl_closed c2311tr_closed
noncomputable def c2311 : VerifiedNonhalting4 := ⟨c2311M,
  GhostNGram.check_neverHalts c2311M c2311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2311t_closed)⟩
noncomputable def c2312M : Machine 4 := unpackMachine4 3459055237
noncomputable def c2312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf343f203370cd0f340f1c3c40cc00c000c0f3300d
noncomputable def c2312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3cff3ffcc3f33fcbff2cfccccf
noncomputable def c2312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2312tl c2312tr
noncomputable def c2312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2312t⟩
theorem c2312tl_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312tl.values = true := by
  decide +kernel
theorem c2312tr_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312tr.values = true := by
  decide +kernel
theorem c2312t_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2312tl c2312tr (by decide +kernel) c2312tl_closed c2312tr_closed
noncomputable def c2312 : VerifiedNonhalting4 := ⟨c2312M,
  GhostNGram.check_neverHalts c2312M c2312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2312t_closed)⟩
noncomputable def c2313M : Machine 4 := unpackMachine4 3459055257
noncomputable def c2313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf340f2c33700d03343cdc3c403103c40cc00c000c0f3000d
noncomputable def c2313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cccff33f3cf3fcc3f3cfccff20fcb3f2ffcbff3
noncomputable def c2313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2313tl c2313tr
noncomputable def c2313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2313t⟩
theorem c2313tl_closed : every (GhostNGram.checkLocal c2313M c2313S 1) c2313tl.values = true := by
  decide +kernel
theorem c2313tr_closed : every (GhostNGram.checkLocal c2313M c2313S 1) c2313tr.values = true := by
  decide +kernel
theorem c2313t_closed : every (GhostNGram.checkLocal c2313M c2313S 1) c2313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2313tl c2313tr (by decide +kernel) c2313tl_closed c2313tr_closed
noncomputable def c2313 : VerifiedNonhalting4 := ⟨c2313M,
  GhostNGram.check_neverHalts c2313M c2313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2313t_closed)⟩
noncomputable def c2314M : Machine 4 := unpackMachine4 3459055277
noncomputable def c2314tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cdc03c400cdc0334c031000c0000cc003000f1
noncomputable def c2314tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc3f2f0fc803f2000c830f2cc3cb03f2
noncomputable def c2314tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c2314tll c2314tlr
noncomputable def c2314trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcf3ff33ffcfcff303fcf0ff333fcc3ff3
noncomputable def c2314trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3f33cf3cf3fc3cf00f3f03cf30f3c33cf
noncomputable def c2314tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12303) c2314trl c2314trr
noncomputable def c2314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196851) c2314tl c2314tr
noncomputable def c2314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2314t⟩
theorem c2314tll_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314tll.values = true := by
  decide +kernel
theorem c2314tlr_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314tlr.values = true := by
  decide +kernel
theorem c2314tl_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c2314tll c2314tlr (by decide +kernel) c2314tll_closed c2314tlr_closed
theorem c2314trl_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314trl.values = true := by
  decide +kernel
theorem c2314trr_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314trr.values = true := by
  decide +kernel
theorem c2314tr_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12303) c2314trl c2314trr (by decide +kernel) c2314trl_closed c2314trr_closed
theorem c2314t_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196851) c2314tl c2314tr (by decide +kernel) c2314tl_closed c2314tr_closed
noncomputable def c2314 : VerifiedNonhalting4 := ⟨c2314M,
  GhostNGram.check_neverHalts c2314M c2314S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2314t_closed)⟩
noncomputable def c2315M : Machine 4 := unpackMachine4 3459055297
noncomputable def c2315tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x340f1c3c43cc00c000c0330031
noncomputable def c2315tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcb0f20fcb3cd03370cd0f340f2
noncomputable def c2315tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c2315tll c2315tlr
noncomputable def c2315tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccf033cccf0f3fff3cfccff3f0cfff200ccc330fcc00f
noncomputable def c2315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2315tl c2315tr
noncomputable def c2315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2315t⟩
theorem c2315tll_closed : every (GhostNGram.checkLocal c2315M c2315S 1) c2315tll.values = true := by
  decide +kernel
theorem c2315tlr_closed : every (GhostNGram.checkLocal c2315M c2315S 1) c2315tlr.values = true := by
  decide +kernel
theorem c2315tl_closed : every (GhostNGram.checkLocal c2315M c2315S 1) c2315tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c2315tll c2315tlr (by decide +kernel) c2315tll_closed c2315tlr_closed
theorem c2315tr_closed : every (GhostNGram.checkLocal c2315M c2315S 1) c2315tr.values = true := by
  decide +kernel
theorem c2315t_closed : every (GhostNGram.checkLocal c2315M c2315S 1) c2315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2315tl c2315tr (by decide +kernel) c2315tl_closed c2315tr_closed
noncomputable def c2315 : VerifiedNonhalting4 := ⟨c2315M,
  GhostNGram.check_neverHalts c2315M c2315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2315t_closed)⟩
noncomputable def c2316M : Machine 4 := unpackMachine4 3459055357
noncomputable def c2316tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c40cc0f300310fc000c00c033003c030c
noncomputable def c2316tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdc03730d03343f1ccc40f1c3c73f1
noncomputable def c2316tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2316tll c2316tlr
noncomputable def c2316trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff20fcb3f23fc8cf2cf340f2c3cbcf2
noncomputable def c2316trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccfcfccff3ffcfccf
noncomputable def c2316tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c2316trl c2316trr
noncomputable def c2316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2316tl c2316tr
noncomputable def c2316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2316t⟩
theorem c2316tll_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316tll.values = true := by
  decide +kernel
theorem c2316tlr_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316tlr.values = true := by
  decide +kernel
theorem c2316tl_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2316tll c2316tlr (by decide +kernel) c2316tll_closed c2316tlr_closed
theorem c2316trl_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316trl.values = true := by
  decide +kernel
theorem c2316trr_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316trr.values = true := by
  decide +kernel
theorem c2316tr_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c2316trl c2316trr (by decide +kernel) c2316trl_closed c2316trr_closed
theorem c2316t_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2316tl c2316tr (by decide +kernel) c2316tl_closed c2316tr_closed
noncomputable def c2316 : VerifiedNonhalting4 := ⟨c2316M,
  GhostNGram.check_neverHalts c2316M c2316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2316t_closed)⟩
noncomputable def c2317M : Machine 4 := unpackMachine4 3459055377
noncomputable def c2317tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f10f33031ccc400c0c300f000c03300fc00cc
noncomputable def c2317tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332cccb3cd00cb03203370cdcfc700dcc343cd
noncomputable def c2317tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2317tll c2317tlr
noncomputable def c2317trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfcf0f333cfcf33fcbff2f3c83f2cfc80f3
noncomputable def c2317trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fccf0f3f3cf3c3ff0fffccc0ff03cccf
noncomputable def c2317tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2317trl c2317trr
noncomputable def c2317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2317tl c2317tr
noncomputable def c2317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2317t⟩
theorem c2317tll_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317tll.values = true := by
  decide +kernel
theorem c2317tlr_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317tlr.values = true := by
  decide +kernel
theorem c2317tl_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2317tll c2317tlr (by decide +kernel) c2317tll_closed c2317tlr_closed
theorem c2317trl_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317trl.values = true := by
  decide +kernel
theorem c2317trr_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317trr.values = true := by
  decide +kernel
theorem c2317tr_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2317trl c2317trr (by decide +kernel) c2317trl_closed c2317trr_closed
theorem c2317t_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2317tl c2317tr (by decide +kernel) c2317tl_closed c2317tr_closed
noncomputable def c2317 : VerifiedNonhalting4 := ⟨c2317M,
  GhostNGram.check_neverHalts c2317M c2317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2317t_closed)⟩
noncomputable def c2318M : Machine 4 := unpackMachine4 3459055397
noncomputable def c2318tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03c70f1c0343cc00c000c0333031
noncomputable def c2318tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcb3f23fcbcf20f373cd33c83f2
noncomputable def c2318tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2318tll c2318tlr
noncomputable def c2318trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcccf30fcc333c0ccc33f0cf333
noncomputable def c2318trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccfffcfc0f333c3cf
noncomputable def c2318tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2318trl c2318trr
noncomputable def c2318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2318tl c2318tr
noncomputable def c2318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2318t⟩
theorem c2318tll_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318tll.values = true := by
  decide +kernel
theorem c2318tlr_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318tlr.values = true := by
  decide +kernel
theorem c2318tl_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2318tll c2318tlr (by decide +kernel) c2318tll_closed c2318tlr_closed
theorem c2318trl_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318trl.values = true := by
  decide +kernel
theorem c2318trr_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318trr.values = true := by
  decide +kernel
theorem c2318tr_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2318trl c2318trr (by decide +kernel) c2318trl_closed c2318trr_closed
theorem c2318t_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2318tl c2318tr (by decide +kernel) c2318tl_closed c2318tr_closed
noncomputable def c2318 : VerifiedNonhalting4 := ⟨c2318M,
  GhostNGram.check_neverHalts c2318M c2318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2318t_closed)⟩
noncomputable def c2319M : Machine 4 := unpackMachine4 3459055437
noncomputable def c2319tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc30f3c3c03f003c00c0c30f0c303c
noncomputable def c2319tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33700d03340f10ff0ffcfff30f1
noncomputable def c2319tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2319tll c2319tlr
noncomputable def c2319trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccff2ffc83f2f3343cdcf373f2
noncomputable def c2319trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf3fcfff3333c3cf
noncomputable def c2319tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2319trl c2319trr
noncomputable def c2319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2319tl c2319tr
noncomputable def c2319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2319t⟩
theorem c2319tll_closed : every (GhostNGram.checkLocal c2319M c2319S 1) c2319tll.values = true := by
  decide +kernel
theorem c2319tlr_closed : every (GhostNGram.checkLocal c2319M c2319S 1) c2319tlr.values = true := by
  decide +kernel
theorem c2319tl_closed : every (GhostNGram.checkLocal c2319M c2319S 1) c2319tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2319tll c2319tlr (by decide +kernel) c2319tll_closed c2319tlr_closed
theorem c2319trl_closed : every (GhostNGram.checkLocal c2319M c2319S 1) c2319trl.values = true := by
  decide +kernel
theorem c2319trr_closed : every (GhostNGram.checkLocal c2319M c2319S 1) c2319trr.values = true := by
  decide +kernel
theorem c2319tr_closed : every (GhostNGram.checkLocal c2319M c2319S 1) c2319tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2319trl c2319trr (by decide +kernel) c2319trl_closed c2319trr_closed
theorem c2319t_closed : every (GhostNGram.checkLocal c2319M c2319S 1) c2319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2319tl c2319tr (by decide +kernel) c2319tl_closed c2319tr_closed
noncomputable def c2319 : VerifiedNonhalting4 := ⟨c2319M,
  GhostNGram.check_neverHalts c2319M c2319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2319t_closed)⟩
noncomputable def c2320M : Machine 4 := unpackMachine4 3459055477
noncomputable def c2320tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3f203fcf03f20c0c803f230fc8000d3033400f1000c3003cc03c7c0cd
noncomputable def c2320tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3ff3cfc033c33cfccf3cfff3fffcc3ff333fcfcff3cffcc00cf
noncomputable def c2320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200691) c2320tl c2320tr
noncomputable def c2320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2320t⟩
theorem c2320tl_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320tl.values = true := by
  decide +kernel
theorem c2320tr_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320tr.values = true := by
  decide +kernel
theorem c2320t_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200691) c2320tl c2320tr (by decide +kernel) c2320tl_closed c2320tr_closed
noncomputable def c2320 : VerifiedNonhalting4 := ⟨c2320M,
  GhostNGram.check_neverHalts c2320M c2320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2320t_closed)⟩
noncomputable def c2321M : Machine 4 := unpackMachine4 3459055497
noncomputable def c2321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f233cbcf20f340cdc3373cdc3c703103c40fc00c003c0ff300d
noncomputable def c2321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33cc0f333c3cf3fcc3f3cfccc333fcbff2f0cfff3
noncomputable def c2321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2321tl c2321tr
noncomputable def c2321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2321t⟩
theorem c2321tl_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321tl.values = true := by
  decide +kernel
theorem c2321tr_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321tr.values = true := by
  decide +kernel
theorem c2321t_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2321tl c2321tr (by decide +kernel) c2321tl_closed c2321tr_closed
noncomputable def c2321 : VerifiedNonhalting4 := ⟨c2321M,
  GhostNGram.check_neverHalts c2321M c2321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2321t_closed)⟩
noncomputable def c2322M : Machine 4 := unpackMachine4 3459055557
noncomputable def c2322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cdcf340cdcfc700dc3340f1c3c40fc00c003c0ff03f1
noncomputable def c2322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3f3f33fcfff2cfc8ff20fcfff3
noncomputable def c2322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2322tl c2322tr
noncomputable def c2322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2322t⟩
theorem c2322tl_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322tl.values = true := by
  decide +kernel
theorem c2322tr_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322tr.values = true := by
  decide +kernel
theorem c2322t_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2322tl c2322tr (by decide +kernel) c2322tl_closed c2322tr_closed
noncomputable def c2322 : VerifiedNonhalting4 := ⟨c2322M,
  GhostNGram.check_neverHalts c2322M c2322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2322t_closed)⟩
noncomputable def c2323M : Machine 4 := unpackMachine4 3459055577
noncomputable def c2323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf2c3c83cd03370cdcf340f1c3c40fc00c003c0ff300d
noncomputable def c2323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3f3f33fcfff2cfc8ff20fcfff3
noncomputable def c2323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2323tl c2323tr
noncomputable def c2323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2323t⟩
theorem c2323tl_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323tl.values = true := by
  decide +kernel
theorem c2323tr_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323tr.values = true := by
  decide +kernel
theorem c2323t_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2323tl c2323tr (by decide +kernel) c2323tl_closed c2323tr_closed
noncomputable def c2323 : VerifiedNonhalting4 := ⟨c2323M,
  GhostNGram.check_neverHalts c2323M c2323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2323t_closed)⟩
noncomputable def c2324M : Machine 4 := unpackMachine4 3459055597
noncomputable def c2324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f233cbcf20f340cdc3373cdc3c703103c40fc00c003c0ff300d
noncomputable def c2324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33cc0f333c3cf3fcc3f3cfcc0f33fcbff2c3cfff3
noncomputable def c2324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2324tl c2324tr
noncomputable def c2324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2324t⟩
theorem c2324tl_closed : every (GhostNGram.checkLocal c2324M c2324S 1) c2324tl.values = true := by
  decide +kernel
theorem c2324tr_closed : every (GhostNGram.checkLocal c2324M c2324S 1) c2324tr.values = true := by
  decide +kernel
theorem c2324t_closed : every (GhostNGram.checkLocal c2324M c2324S 1) c2324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2324tl c2324tr (by decide +kernel) c2324tl_closed c2324tr_closed
noncomputable def c2324 : VerifiedNonhalting4 := ⟨c2324M,
  GhostNGram.check_neverHalts c2324M c2324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2324t_closed)⟩
noncomputable def c2325M : Machine 4 := unpackMachine4 3462271217
noncomputable def c2325tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3000e03fcf03f230fcbc3f230337c0cd000c000f1c03c403f2
noncomputable def c2325tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3c33cfccf3cf3cfcffccfff333fcfcff30ffcffff3
noncomputable def c2325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200691) c2325tl c2325tr
noncomputable def c2325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2325t⟩
theorem c2325tl_closed : every (GhostNGram.checkLocal c2325M c2325S 2) c2325tl.values = true := by
  decide +kernel
theorem c2325tr_closed : every (GhostNGram.checkLocal c2325M c2325S 2) c2325tr.values = true := by
  decide +kernel
theorem c2325t_closed : every (GhostNGram.checkLocal c2325M c2325S 2) c2325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200691) c2325tl c2325tr (by decide +kernel) c2325tl_closed c2325tr_closed
noncomputable def c2325 : VerifiedNonhalting4 := ⟨c2325M,
  GhostNGram.check_neverHalts c2325M c2325S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2325t_closed)⟩
noncomputable def c2326M : Machine 4 := unpackMachine4 3478271217
noncomputable def c2326t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf3c03ce03fcf0c0e00fcb000ec3c38c0cd0c3c40cf103cc00030300c0cc30003c4cccd
noncomputable def c2326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c2326t⟩
theorem c2326t_closed : every (GhostNGram.checkLocal c2326M c2326S 2) c2326t.values = true := by
  decide +kernel
noncomputable def c2326 : VerifiedNonhalting4 := ⟨c2326M,
  GhostNGram.check_neverHalts c2326M c2326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2326t_closed)⟩
noncomputable def c2327M : Machine 4 := unpackMachine4 3494271217
noncomputable def c2327tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3f2000fb03f2f033403f230fc800cdc033400f1000c03030c03c4c0cd
noncomputable def c2327tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3ff3cffffcc33cfccf3c3ff3cffcccff303fcf0ff3f3fccfff3
noncomputable def c2327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196670) c2327tl c2327tr
noncomputable def c2327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2327t⟩
theorem c2327tl_closed : every (GhostNGram.checkLocal c2327M c2327S 2) c2327tl.values = true := by
  decide +kernel
theorem c2327tr_closed : every (GhostNGram.checkLocal c2327M c2327S 2) c2327tr.values = true := by
  decide +kernel
theorem c2327t_closed : every (GhostNGram.checkLocal c2327M c2327S 2) c2327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196670) c2327tl c2327tr (by decide +kernel) c2327tl_closed c2327tr_closed
noncomputable def c2327 : VerifiedNonhalting4 := ⟨c2327M,
  GhostNGram.check_neverHalts c2327M c2327S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2327t_closed)⟩
noncomputable def c2328M : Machine 4 := unpackMachine4 3510271217
noncomputable def c2328tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cd30f3433f103fc43ff103fc0cff0000c0c0f030fc000f1
noncomputable def c2328tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3f0ffe03fcc33cfc03fb03fe00fc80ff2c00f80ffe
noncomputable def c2328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c2328tl c2328tr
noncomputable def c2328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2328t⟩
theorem c2328tl_closed : every (GhostNGram.checkLocal c2328M c2328S 2) c2328tl.values = true := by
  decide +kernel
theorem c2328tr_closed : every (GhostNGram.checkLocal c2328M c2328S 2) c2328tr.values = true := by
  decide +kernel
theorem c2328t_closed : every (GhostNGram.checkLocal c2328M c2328S 2) c2328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c2328tl c2328tr (by decide +kernel) c2328tl_closed c2328tr_closed
noncomputable def c2328 : VerifiedNonhalting4 := ⟨c2328M,
  GhostNGram.check_neverHalts c2328M c2328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2328t_closed)⟩
noncomputable def c2329M : Machine 4 := unpackMachine4 3459095217
noncomputable def c2329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0fcb0cdcf343f3cc340f1c03433000c0c303cc00cd
noncomputable def c2329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2329t⟩
theorem c2329t_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329t.values = true := by
  decide +kernel
noncomputable def c2329 : VerifiedNonhalting4 := ⟨c2329M,
  GhostNGram.check_neverHalts c2329M c2329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2329t_closed)⟩
noncomputable def c2330M : Machine 4 := unpackMachine4 3478303217
noncomputable def c2330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf033b3cd0fc83f3cc340f1c034c3100c03303cc70cd
noncomputable def c2330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2330t⟩
theorem c2330t_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330t.values = true := by
  decide +kernel
noncomputable def c2330 : VerifiedNonhalting4 := ⟨c2330M,
  GhostNGram.check_neverHalts c2330M c2330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2330t_closed)⟩
noncomputable def c2331M : Machine 4 := unpackMachine4 3510303217
noncomputable def c2331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccf0fcb0cdcf340fec0340f10fc4c3100c03f03cc730d
noncomputable def c2331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2331t⟩
theorem c2331t_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331t.values = true := by
  decide +kernel
noncomputable def c2331 : VerifiedNonhalting4 := ⟨c2331M,
  GhostNGram.check_neverHalts c2331M c2331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2331t_closed)⟩
noncomputable def c2332M : Machine 4 := unpackMachine4 3459135277
noncomputable def c2332t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3f33cf03fcc30f3cc3ccf00f3c3c8c0fd300cbc031000c3300c003c403f2
noncomputable def c2332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c2332t⟩
theorem c2332t_closed : every (GhostNGram.checkLocal c2332M c2332S 2) c2332t.values = true := by
  decide +kernel
noncomputable def c2332 : VerifiedNonhalting4 := ⟨c2332M,
  GhostNGram.check_neverHalts c2332M c2332S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2332t_closed)⟩
noncomputable def c2333M : Machine 4 := unpackMachine4 3459135337
noncomputable def c2333t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc33cf003f4c0fd00fc8300ccc030000c000c030303003000f1
noncomputable def c2333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2333t⟩
theorem c2333t_closed : every (GhostNGram.checkLocal c2333M c2333S 2) c2333t.values = true := by
  decide +kernel
noncomputable def c2333 : VerifiedNonhalting4 := ⟨c2333M,
  GhostNGram.check_neverHalts c2333M c2333S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2333t_closed)⟩
noncomputable def c2334M : Machine 4 := unpackMachine4 3459135477
noncomputable def c2334t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc33c33cf00fc80ff30c33cc03d303f7303c000c33030003c4f032
noncomputable def c2334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c2334t⟩
theorem c2334t_closed : every (GhostNGram.checkLocal c2334M c2334S 2) c2334t.values = true := by
  decide +kernel
noncomputable def c2334 : VerifiedNonhalting4 := ⟨c2334M,
  GhostNGram.check_neverHalts c2334M c2334S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2334t_closed)⟩
noncomputable def c2335M : Machine 4 := unpackMachine4 3459135537
noncomputable def c2335tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff0cffc30ff033fcccff3303c303f00ff0000c033f00ffc330fc
noncomputable def c2335tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c3fcf00fc80ff203fccc3fd03ff40ff1cfff000f1303f4cffd
noncomputable def c2335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c2335tl c2335tr
noncomputable def c2335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2335t⟩
theorem c2335tl_closed : every (GhostNGram.checkLocal c2335M c2335S 2) c2335tl.values = true := by
  decide +kernel
theorem c2335tr_closed : every (GhostNGram.checkLocal c2335M c2335S 2) c2335tr.values = true := by
  decide +kernel
theorem c2335t_closed : every (GhostNGram.checkLocal c2335M c2335S 2) c2335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c2335tl c2335tr (by decide +kernel) c2335tl_closed c2335tr_closed
noncomputable def c2335 : VerifiedNonhalting4 := ⟨c2335M,
  GhostNGram.check_neverHalts c2335M c2335S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2335t_closed)⟩
noncomputable def c2336M : Machine 4 := unpackMachine4 3494351217
noncomputable def c2336t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cffc0f80ff3cc0fbf0fd00fc8f03ecc3f4c0fd0c3f7f030000c0f030003c4f0fd
noncomputable def c2336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c2336t⟩
theorem c2336t_closed : every (GhostNGram.checkLocal c2336M c2336S 2) c2336t.values = true := by
  decide +kernel
noncomputable def c2336 : VerifiedNonhalting4 := ⟨c2336M,
  GhostNGram.check_neverHalts c2336M c2336S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2336t_closed)⟩
noncomputable def c2337M : Machine 4 := unpackMachine4 3459175217
noncomputable def c2337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0fc83fdcff43f3c0f40f10fc43f000c0cf03fc30fd
noncomputable def c2337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2337t⟩
theorem c2337t_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337t.values = true := by
  decide +kernel
noncomputable def c2337 : VerifiedNonhalting4 := ⟨c2337M,
  GhostNGram.check_neverHalts c2337M c2337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2337t_closed)⟩
noncomputable def c2338M : Machine 4 := unpackMachine4 3478383217
noncomputable def c2338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0f3b3fd0fc83f3ccf4ff1c0f40f100c033033c70fd
noncomputable def c2338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2338t⟩
theorem c2338t_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338t.values = true := by
  decide +kernel
noncomputable def c2338 : VerifiedNonhalting4 := ⟨c2338M,
  GhostNGram.check_neverHalts c2338M c2338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2338t_closed)⟩
noncomputable def c2339M : Machine 4 := unpackMachine4 3510383217
noncomputable def c2339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0ffb3fd0fc83f3c0f43f13fc40f100c03f033c70fd
noncomputable def c2339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2339t⟩
theorem c2339t_closed : every (GhostNGram.checkLocal c2339M c2339S 1) c2339t.values = true := by
  decide +kernel
noncomputable def c2339 : VerifiedNonhalting4 := ⟨c2339M,
  GhostNGram.check_neverHalts c2339M c2339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2339t_closed)⟩
noncomputable def c2340M : Machine 4 := unpackMachine4 4742247337
noncomputable def c2340tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccc3033030c003300330000c0c030330c3000c
noncomputable def c2340tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3c03ce03fccc0ce0c3c40cf100fc8ccce
noncomputable def c2340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2340tl c2340tr
noncomputable def c2340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0x3300), c2340t⟩
theorem c2340tl_closed : every (GhostNGram.checkLocal c2340M c2340S 2) c2340tl.values = true := by
  decide +kernel
theorem c2340tr_closed : every (GhostNGram.checkLocal c2340M c2340S 2) c2340tr.values = true := by
  decide +kernel
theorem c2340t_closed : every (GhostNGram.checkLocal c2340M c2340S 2) c2340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2340tl c2340tr (by decide +kernel) c2340tl_closed c2340tr_closed
noncomputable def c2340 : VerifiedNonhalting4 := ⟨c2340M,
  GhostNGram.check_neverHalts c2340M c2340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2340t_closed)⟩
noncomputable def c2341M : Machine 4 := unpackMachine4 4742247457
noncomputable def c2341tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300ce3033bc3f2c0fc8c3f20033800f1c03c7003c000c0003c0c0c403f2
noncomputable def c2341tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3ff3cffffcc33cfccf3c3ff3cffcccff303fcf0ff3f3fccfff3
noncomputable def c2341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245966) c2341tl c2341tr
noncomputable def c2341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2341t⟩
theorem c2341tl_closed : every (GhostNGram.checkLocal c2341M c2341S 2) c2341tl.values = true := by
  decide +kernel
theorem c2341tr_closed : every (GhostNGram.checkLocal c2341M c2341S 2) c2341tr.values = true := by
  decide +kernel
theorem c2341t_closed : every (GhostNGram.checkLocal c2341M c2341S 2) c2341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245966) c2341tl c2341tr (by decide +kernel) c2341tl_closed c2341tr_closed
noncomputable def c2341 : VerifiedNonhalting4 := ⟨c2341M,
  GhostNGram.check_neverHalts c2341M c2341S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2341t_closed)⟩
noncomputable def c2342M : Machine 4 := unpackMachine4 4742247537
noncomputable def c2342tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3ff000f100ff303fc03ff0cff0c00f0c3f0000c0c0f003fc300fc
noncomputable def c2342tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0ff3c0fce33f380ff303fc8c0ce03fc43ff100fc8c3ce
noncomputable def c2342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c2342tl c2342tr
noncomputable def c2342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2342t⟩
theorem c2342tl_closed : every (GhostNGram.checkLocal c2342M c2342S 2) c2342tl.values = true := by
  decide +kernel
theorem c2342tr_closed : every (GhostNGram.checkLocal c2342M c2342S 2) c2342tr.values = true := by
  decide +kernel
theorem c2342t_closed : every (GhostNGram.checkLocal c2342M c2342S 2) c2342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c2342tl c2342tr (by decide +kernel) c2342tl_closed c2342tr_closed
noncomputable def c2342 : VerifiedNonhalting4 := ⟨c2342M,
  GhostNGram.check_neverHalts c2342M c2342S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2342t_closed)⟩
noncomputable def c2343M : Machine 4 := unpackMachine4 4745455217
noncomputable def c2343tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0ce03fccc3f2f0fc8c0cec003403f2000c000f1c03c703f2
noncomputable def c2343tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3c33cfccf3cf3cfcffccfff333fcfcff30ffcffff3
noncomputable def c2343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200691) c2343tl c2343tr
noncomputable def c2343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2343t⟩
theorem c2343tl_closed : every (GhostNGram.checkLocal c2343M c2343S 2) c2343tl.values = true := by
  decide +kernel
theorem c2343tr_closed : every (GhostNGram.checkLocal c2343M c2343S 2) c2343tr.values = true := by
  decide +kernel
theorem c2343t_closed : every (GhostNGram.checkLocal c2343M c2343S 2) c2343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200691) c2343tl c2343tr (by decide +kernel) c2343tl_closed c2343tr_closed
noncomputable def c2343 : VerifiedNonhalting4 := ⟨c2343M,
  GhostNGram.check_neverHalts c2343M c2343S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2343t_closed)⟩
noncomputable def c2344M : Machine 4 := unpackMachine4 4745495217
noncomputable def c2344tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c0d0c3c40cf1c00340330000c0c030330c000f1
noncomputable def c2344tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3c03ce03fccc0ce003340ccd00fc8ccce
noncomputable def c2344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197389) c2344tl c2344tr
noncomputable def c2344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0x3300), c2344t⟩
theorem c2344tl_closed : every (GhostNGram.checkLocal c2344M c2344S 2) c2344tl.values = true := by
  decide +kernel
theorem c2344tr_closed : every (GhostNGram.checkLocal c2344M c2344S 2) c2344tr.values = true := by
  decide +kernel
theorem c2344t_closed : every (GhostNGram.checkLocal c2344M c2344S 2) c2344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197389) c2344tl c2344tr (by decide +kernel) c2344tl_closed c2344tr_closed
noncomputable def c2344 : VerifiedNonhalting4 := ⟨c2344M,
  GhostNGram.check_neverHalts c2344M c2344S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2344t_closed)⟩
noncomputable def c2345M : Machine 4 := unpackMachine4 4745575217
noncomputable def c2345tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03f403fd03fc43ff1c00f4cff0003c4c3f0000c0c0f003fc033f1
noncomputable def c2345tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0ff3c0fce33f380ff303fc8c0ce03ff70ffd00fc8c3ce
noncomputable def c2345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197629) c2345tl c2345tr
noncomputable def c2345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2345t⟩
theorem c2345tl_closed : every (GhostNGram.checkLocal c2345M c2345S 2) c2345tl.values = true := by
  decide +kernel
theorem c2345tr_closed : every (GhostNGram.checkLocal c2345M c2345S 2) c2345tr.values = true := by
  decide +kernel
theorem c2345t_closed : every (GhostNGram.checkLocal c2345M c2345S 2) c2345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197629) c2345tl c2345tr (by decide +kernel) c2345tl_closed c2345tr_closed
noncomputable def c2345 : VerifiedNonhalting4 := ⟨c2345M,
  GhostNGram.check_neverHalts c2345M c2345S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2345t_closed)⟩
noncomputable def c2346M : Machine 4 := unpackMachine4 4758263217
noncomputable def c2346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d03c43f1003403100c0c303cc0331
noncomputable def c2346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcfcf383f3333f30e03c83f2c03b0ce
noncomputable def c2346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2346tl c2346tr
noncomputable def c2346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2346t⟩
theorem c2346tl_closed : every (GhostNGram.checkLocal c2346M c2346S 1) c2346tl.values = true := by
  decide +kernel
theorem c2346tr_closed : every (GhostNGram.checkLocal c2346M c2346S 1) c2346tr.values = true := by
  decide +kernel
theorem c2346t_closed : every (GhostNGram.checkLocal c2346M c2346S 1) c2346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2346tl c2346tr (by decide +kernel) c2346tl_closed c2346tr_closed
noncomputable def c2346 : VerifiedNonhalting4 := ⟨c2346M,
  GhostNGram.check_neverHalts c2346M c2346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2346t_closed)⟩
noncomputable def c2347M : Machine 4 := unpackMachine4 4758271217
noncomputable def c2347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccfc33830ecc3b3ce00380cd0fc8f3000c0c3003c700e
noncomputable def c2347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2347t⟩
theorem c2347t_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347t.values = true := by
  decide +kernel
noncomputable def c2347 : VerifiedNonhalting4 := ⟨c2347M,
  GhostNGram.check_neverHalts c2347M c2347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2347t_closed)⟩
noncomputable def c2348M : Machine 4 := unpackMachine4 4758279217
noncomputable def c2348tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00e3033800f2300cbc03200fc800cd033343330000c03030003c40032
noncomputable def c2348tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33c33cf3c03ff00f00c3c0ff30003ff0f30c3ccf0f300fcc300f
noncomputable def c2348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c2348tl c2348tr
noncomputable def c2348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xfcf0c0), c2348t⟩
theorem c2348tl_closed : every (GhostNGram.checkLocal c2348M c2348S 2) c2348tl.values = true := by
  decide +kernel
theorem c2348tr_closed : every (GhostNGram.checkLocal c2348M c2348S 2) c2348tr.values = true := by
  decide +kernel
theorem c2348t_closed : every (GhostNGram.checkLocal c2348M c2348S 2) c2348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c2348tl c2348tr (by decide +kernel) c2348tl_closed c2348tr_closed
noncomputable def c2348 : VerifiedNonhalting4 := ⟨c2348M,
  GhostNGram.check_neverHalts c2348M c2348S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2348t_closed)⟩
noncomputable def c2349M : Machine 4 := unpackMachine4 4758295217
noncomputable def c2349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfcf3b30ec3383f30fc80f1033433000c0c303cc300e
noncomputable def c2349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2349t⟩
theorem c2349t_closed : every (GhostNGram.checkLocal c2349M c2349S 1) c2349t.values = true := by
  decide +kernel
noncomputable def c2349 : VerifiedNonhalting4 := ⟨c2349M,
  GhostNGram.check_neverHalts c2349M c2349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2349t_closed)⟩
noncomputable def c2350M : Machine 4 := unpackMachine4 4758303217
noncomputable def c2350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccfc33b00ecc3b3ce03c80f10334f3000c0c300cc43f2
noncomputable def c2350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2350t⟩
theorem c2350t_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350t.values = true := by
  decide +kernel
noncomputable def c2350 : VerifiedNonhalting4 := ⟨c2350M,
  GhostNGram.check_neverHalts c2350M c2350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2350t_closed)⟩
noncomputable def c2351M : Machine 4 := unpackMachine4 4758311217
noncomputable def c2351tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333c803f2033340332303c83330003c40c30000c0f0303f0c030cd
noncomputable def c2351tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f33c33cf03fcc330f3c33cccce033cfc30ef3038030e3033833f3
noncomputable def c2351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245774) c2351tl c2351tr
noncomputable def c2351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c2351t⟩
theorem c2351tl_closed : every (GhostNGram.checkLocal c2351M c2351S 2) c2351tl.values = true := by
  decide +kernel
theorem c2351tr_closed : every (GhostNGram.checkLocal c2351M c2351S 2) c2351tr.values = true := by
  decide +kernel
theorem c2351t_closed : every (GhostNGram.checkLocal c2351M c2351S 2) c2351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245774) c2351tl c2351tr (by decide +kernel) c2351tl_closed c2351tr_closed
noncomputable def c2351 : VerifiedNonhalting4 := ⟨c2351M,
  GhostNGram.check_neverHalts c2351M c2351S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2351t_closed)⟩
noncomputable def c2352M : Machine 4 := unpackMachine4 4758319217
noncomputable def c2352tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0383f2cfc80f2c0cb332c3c8ccd03c40cd3cc003030c3c30fcc3ccd
noncomputable def c2352tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3ff0f0c3cf0f333fff30fccff333cf0cecf38333f3cfc0f
noncomputable def c2352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c2352tl c2352tr
noncomputable def c2352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2352t⟩
theorem c2352tl_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352tl.values = true := by
  decide +kernel
theorem c2352tr_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352tr.values = true := by
  decide +kernel
theorem c2352t_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c2352tl c2352tr (by decide +kernel) c2352tl_closed c2352tr_closed
noncomputable def c2352 : VerifiedNonhalting4 := ⟨c2352M,
  GhostNGram.check_neverHalts c2352M c2352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2352t_closed)⟩
noncomputable def c2353M : Machine 4 := unpackMachine4 4758359217
noncomputable def c2353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300e0fcb3f2cccbcfdc0cb0f203f7f3003c7c3000c0c303cc0cfd
noncomputable def c2353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcffc3fc0f3c3cccfffcc3f33fcccf3c33b3cef3ccc0f
noncomputable def c2353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c2353tl c2353tr
noncomputable def c2353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2353t⟩
theorem c2353tl_closed : every (GhostNGram.checkLocal c2353M c2353S 1) c2353tl.values = true := by
  decide +kernel
theorem c2353tr_closed : every (GhostNGram.checkLocal c2353M c2353S 1) c2353tr.values = true := by
  decide +kernel
theorem c2353t_closed : every (GhostNGram.checkLocal c2353M c2353S 1) c2353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c2353tl c2353tr (by decide +kernel) c2353tl_closed c2353tr_closed
noncomputable def c2353 : VerifiedNonhalting4 := ⟨c2353M,
  GhostNGram.check_neverHalts c2353M c2353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2353t_closed)⟩
noncomputable def c2354M : Machine 4 := unpackMachine4 4758375217
noncomputable def c2354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccfc33b00ecc3b3ce03f40f10fc4f3000c0c300fc03f2
noncomputable def c2354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2354t⟩
theorem c2354t_closed : every (GhostNGram.checkLocal c2354M c2354S 1) c2354t.values = true := by
  decide +kernel
noncomputable def c2354 : VerifiedNonhalting4 := ⟨c2354M,
  GhostNGram.check_neverHalts c2354M c2354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2354t_closed)⟩
noncomputable def c2355M : Machine 4 := unpackMachine4 4758383217
noncomputable def c2355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfcf3b30ec3383f30fc83f103f4f3000c0c3003c700e
noncomputable def c2355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2355t⟩
theorem c2355t_closed : every (GhostNGram.checkLocal c2355M c2355S 1) c2355t.values = true := by
  decide +kernel
noncomputable def c2355 : VerifiedNonhalting4 := ⟨c2355M,
  GhostNGram.check_neverHalts c2355M c2355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2355t_closed)⟩
noncomputable def c2356M : Machine 4 := unpackMachine4 4758391217
noncomputable def c2356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3f3cecc3b0ce0fcc0fd0fc8f3000c0c3003c700e
noncomputable def c2356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2356t⟩
theorem c2356t_closed : every (GhostNGram.checkLocal c2356M c2356S 1) c2356t.values = true := by
  decide +kernel
noncomputable def c2356 : VerifiedNonhalting4 := ⟨c2356M,
  GhostNGram.check_neverHalts c2356M c2356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2356t_closed)⟩
noncomputable def c2357M : Machine 4 := unpackMachine4 4758399217
noncomputable def c2357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3f3cecc3b0ce0fcc0fd0fc8f3000c0c3003c700e
noncomputable def c2357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2357t⟩
theorem c2357t_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357t.values = true := by
  decide +kernel
noncomputable def c2357 : VerifiedNonhalting4 := ⟨c2357M,
  GhostNGram.check_neverHalts c2357M c2357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2357t_closed)⟩
noncomputable def c2358M : Machine 4 := unpackMachine4 4761447217
noncomputable def c2358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccfc33b30e033b3ce0fc80f103c833100c0c313cc700e
noncomputable def c2358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2358t⟩
theorem c2358t_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358t.values = true := by
  decide +kernel
noncomputable def c2358 : VerifiedNonhalting4 := ⟨c2358M,
  GhostNGram.check_neverHalts c2358M c2358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2358t_closed)⟩
noncomputable def c2359M : Machine 4 := unpackMachine4 4774247237
noncomputable def c2359tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f1f03c730cc003c700f130033300c000c30030300c030cc
noncomputable def c2359tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fef03fb33f23cfcbf3f230fcbc3f2cc3c403f2c0fc833f2
noncomputable def c2359tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c2359tll c2359tlr
noncomputable def c2359trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff3fffcfcff30ffcf3ff303fcf0ff3c0ff8c3fef0ff8cff3
noncomputable def c2359trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcffff3fcfcf0ff3f3fcf03f3f0fcfccf3cf3cffcf3ccfcf
noncomputable def c2359tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13263) c2359trl c2359trr
noncomputable def c2359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c2359tl c2359tr
noncomputable def c2359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2359t⟩
theorem c2359tll_closed : every (GhostNGram.checkLocal c2359M c2359S 2) c2359tll.values = true := by
  decide +kernel
theorem c2359tlr_closed : every (GhostNGram.checkLocal c2359M c2359S 2) c2359tlr.values = true := by
  decide +kernel
theorem c2359tl_closed : every (GhostNGram.checkLocal c2359M c2359S 2) c2359tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c2359tll c2359tlr (by decide +kernel) c2359tll_closed c2359tlr_closed
theorem c2359trl_closed : every (GhostNGram.checkLocal c2359M c2359S 2) c2359trl.values = true := by
  decide +kernel
theorem c2359trr_closed : every (GhostNGram.checkLocal c2359M c2359S 2) c2359trr.values = true := by
  decide +kernel
theorem c2359tr_closed : every (GhostNGram.checkLocal c2359M c2359S 2) c2359tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13263) c2359trl c2359trr (by decide +kernel) c2359trl_closed c2359trr_closed
theorem c2359t_closed : every (GhostNGram.checkLocal c2359M c2359S 2) c2359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c2359tl c2359tr (by decide +kernel) c2359tl_closed c2359tr_closed
noncomputable def c2359 : VerifiedNonhalting4 := ⟨c2359M,
  GhostNGram.check_neverHalts c2359M c2359S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2359t_closed)⟩
noncomputable def c2360M : Machine 4 := unpackMachine4 4774247257
noncomputable def c2360tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03fb00fe303fbc3f2c0fc8c3f2003fb30f2c03c430f2300c400300c033300c003c403f2
noncomputable def c2360tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3cfccf3cf3cff0f3f03cf30f3c33cffffcf3ff33ffcfcff3c3fcccff30ffcc03cf
noncomputable def c2360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c2360tl c2360tr
noncomputable def c2360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2360t⟩
theorem c2360tl_closed : every (GhostNGram.checkLocal c2360M c2360S 2) c2360tl.values = true := by
  decide +kernel
theorem c2360tr_closed : every (GhostNGram.checkLocal c2360M c2360S 2) c2360tr.values = true := by
  decide +kernel
theorem c2360t_closed : every (GhostNGram.checkLocal c2360M c2360S 2) c2360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c2360tl c2360tr (by decide +kernel) c2360tl_closed c2360tr_closed
noncomputable def c2360 : VerifiedNonhalting4 := ⟨c2360M,
  GhostNGram.check_neverHalts c2360M c2360S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2360t_closed)⟩
noncomputable def c2361M : Machine 4 := unpackMachine4 4774247277
noncomputable def c2361t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cf3c03ff00ffc3cf30f33c3cc0ff3303fbc03200fc800f1000c3300c300c830f3
noncomputable def c2361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c2361t⟩
theorem c2361t_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361t.values = true := by
  decide +kernel
noncomputable def c2361 : VerifiedNonhalting4 := ⟨c2361M,
  GhostNGram.check_neverHalts c2361M c2361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2361t_closed)⟩
noncomputable def c2362M : Machine 4 := unpackMachine4 4774247297
noncomputable def c2362t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30cf3f30333c0cff03300fc8c0fe000c3300c003c4c033
noncomputable def c2362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c2362t⟩
theorem c2362t_closed : every (GhostNGram.checkLocal c2362M c2362S 2) c2362t.values = true := by
  decide +kernel
noncomputable def c2362 : VerifiedNonhalting4 := ⟨c2362M,
  GhostNGram.check_neverHalts c2362M c2362S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2362t_closed)⟩
noncomputable def c2363M : Machine 4 := unpackMachine4 4774247397
noncomputable def c2363tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f3f00c803f2303fb0032000c3300c003c4c032
noncomputable def c2363tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cfcc03cf00ffc03c0ff3cc3ccf0f3fc3ccc00f
noncomputable def c2363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c2363tl c2363tr
noncomputable def c2363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c2363t⟩
theorem c2363tl_closed : every (GhostNGram.checkLocal c2363M c2363S 2) c2363tl.values = true := by
  decide +kernel
theorem c2363tr_closed : every (GhostNGram.checkLocal c2363M c2363S 2) c2363tr.values = true := by
  decide +kernel
theorem c2363t_closed : every (GhostNGram.checkLocal c2363M c2363S 2) c2363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c2363tl c2363tr (by decide +kernel) c2363tl_closed c2363tr_closed
noncomputable def c2363 : VerifiedNonhalting4 := ⟨c2363M,
  GhostNGram.check_neverHalts c2363M c2363S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2363t_closed)⟩
noncomputable def c2364M : Machine 4 := unpackMachine4 4774247457
noncomputable def c2364t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cffc3f80ff3cc3f8c0fe0c3f8f0fe003c4f031fc0c4f03c000c3303cfc0f003f2
noncomputable def c2364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c2364t⟩
theorem c2364t_closed : every (GhostNGram.checkLocal c2364M c2364S 2) c2364t.values = true := by
  decide +kernel
noncomputable def c2364 : VerifiedNonhalting4 := ⟨c2364M,
  GhostNGram.check_neverHalts c2364M c2364S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2364t_closed)⟩
noncomputable def c2365M : Machine 4 := unpackMachine4 4774247497
noncomputable def c2365t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf3c0cff03303fcc03f2000c3303c003c4c0fe
noncomputable def c2365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c2365t⟩
theorem c2365t_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365t.values = true := by
  decide +kernel
noncomputable def c2365 : VerifiedNonhalting4 := ⟨c2365M,
  GhostNGram.check_neverHalts c2365M c2365S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2365t_closed)⟩
noncomputable def c2366M : Machine 4 := unpackMachine4 4774247577
noncomputable def c2366t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0x33cf303f80ff3003c40030cc0f003f2
noncomputable def c2366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2366t⟩
theorem c2366t_closed : every (GhostNGram.checkLocal c2366M c2366S 2) c2366t.values = true := by
  decide +kernel
noncomputable def c2366 : VerifiedNonhalting4 := ⟨c2366M,
  GhostNGram.check_neverHalts c2366M c2366S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2366t_closed)⟩
noncomputable def c2367M : Machine 4 := unpackMachine4 4790263217
noncomputable def c2367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3f3333f0fe0fcb03ecff83cd00340cd00c403033c0ff003c40f2
noncomputable def c2367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2367t⟩
theorem c2367t_closed : every (GhostNGram.checkLocal c2367M c2367S 1) c2367t.values = true := by
  decide +kernel
noncomputable def c2367 : VerifiedNonhalting4 := ⟨c2367M,
  GhostNGram.check_neverHalts c2367M c2367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2367t_closed)⟩
noncomputable def c2368M : Machine 4 := unpackMachine4 4790271217
noncomputable def c2368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3f3333c3fe03fb0fecff83f20fc43cd3fc003033c03f003c703e
noncomputable def c2368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2368t⟩
theorem c2368t_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368t.values = true := by
  decide +kernel
noncomputable def c2368 : VerifiedNonhalting4 := ⟨c2368M,
  GhostNGram.check_neverHalts c2368M c2368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2368t_closed)⟩
noncomputable def c2369M : Machine 4 := unpackMachine4 4790279217
noncomputable def c2369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf83f10f343f20fc0ff000c00f033c00f1
noncomputable def c2369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf033cccf0f3f3fe03fb0fe0ff83f3
noncomputable def c2369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2369tl c2369tr
noncomputable def c2369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2369t⟩
theorem c2369tl_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369tl.values = true := by
  decide +kernel
theorem c2369tr_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369tr.values = true := by
  decide +kernel
theorem c2369t_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2369tl c2369tr (by decide +kernel) c2369tl_closed c2369tr_closed
noncomputable def c2369 : VerifiedNonhalting4 := ⟨c2369M,
  GhostNGram.check_neverHalts c2369M c2369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2369t_closed)⟩
noncomputable def c2370M : Machine 4 := unpackMachine4 4790295217
noncomputable def c2370t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfcffb33ec3f83f30fc80f10f34cf000c03303fc303e
noncomputable def c2370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2370t⟩
theorem c2370t_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370t.values = true := by
  decide +kernel
noncomputable def c2370 : VerifiedNonhalting4 := ⟨c2370M,
  GhostNGram.check_neverHalts c2370M c2370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2370t_closed)⟩
noncomputable def c2371M : Machine 4 := unpackMachine4 4790303217
noncomputable def c2371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccfc3fb03eccfb3fe03c80f10f34ff000c0cf00cc43f2
noncomputable def c2371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2371t⟩
theorem c2371t_closed : every (GhostNGram.checkLocal c2371M c2371S 1) c2371t.values = true := by
  decide +kernel
noncomputable def c2371 : VerifiedNonhalting4 := ⟨c2371M,
  GhostNGram.check_neverHalts c2371M c2371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2371t_closed)⟩
noncomputable def c2372M : Machine 4 := unpackMachine4 4790311217
noncomputable def c2372tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cf80ff233fc803f20ff340f3230fc803f13ffc000f13cfc00030033c033f00ffc00fcd
noncomputable def c2372tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffcf3cf3c3fcf0fc3c0ff30ffcc33cff3ffbc3fe33ffbccfef03f8ccfe30ff80cf3
noncomputable def c2372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c2372tl c2372tr
noncomputable def c2372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2372t⟩
theorem c2372tl_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372tl.values = true := by
  decide +kernel
theorem c2372tr_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372tr.values = true := by
  decide +kernel
theorem c2372t_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c2372tl c2372tr (by decide +kernel) c2372tl_closed c2372tr_closed
noncomputable def c2372 : VerifiedNonhalting4 := ⟨c2372M,
  GhostNGram.check_neverHalts c2372M c2372S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2372t_closed)⟩
noncomputable def c2373M : Machine 4 := unpackMachine4 4790319217
noncomputable def c2373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303e0fcb3f203cbfcdc0cb0f20f37ff003c7cf000c0cf03fc0fcd
noncomputable def c2373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcffc3c30f3c3cccfffcc3f33fcccf3cff8333f3cfc0f
noncomputable def c2373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c2373tl c2373tr
noncomputable def c2373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2373t⟩
theorem c2373tl_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373tl.values = true := by
  decide +kernel
theorem c2373tr_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373tr.values = true := by
  decide +kernel
theorem c2373t_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c2373tl c2373tr (by decide +kernel) c2373tl_closed c2373tr_closed
noncomputable def c2373 : VerifiedNonhalting4 := ⟨c2373M,
  GhostNGram.check_neverHalts c2373M c2373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2373t_closed)⟩
noncomputable def c2374M : Machine 4 := unpackMachine4 4790359217
noncomputable def c2374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfc3fb3fe0fcc3fd0fc8ff000c0cf003c703e
noncomputable def c2374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2374t⟩
theorem c2374t_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374t.values = true := by
  decide +kernel
noncomputable def c2374 : VerifiedNonhalting4 := ⟨c2374M,
  GhostNGram.check_neverHalts c2374M c2374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2374t_closed)⟩
noncomputable def c2375M : Machine 4 := unpackMachine4 4790375217
noncomputable def c2375t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfcffb03ec3f83f30ff40f10fc43f000c0cf03fc03f2
noncomputable def c2375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2375t⟩
theorem c2375t_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375t.values = true := by
  decide +kernel
noncomputable def c2375 : VerifiedNonhalting4 := ⟨c2375M,
  GhostNGram.check_neverHalts c2375M c2375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2375t_closed)⟩
noncomputable def c2376M : Machine 4 := unpackMachine4 4790383217
noncomputable def c2376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3f3fec0fb0fe0fcc3f10ff4ff000c0cf003c43f2
noncomputable def c2376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2376t⟩
theorem c2376t_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376t.values = true := by
  decide +kernel
noncomputable def c2376 : VerifiedNonhalting4 := ⟨c2376M,
  GhostNGram.check_neverHalts c2376M c2376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2376t_closed)⟩
noncomputable def c2377M : Machine 4 := unpackMachine4 4790391217
noncomputable def c2377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfc3fb3fe0fcc3fd0fc8ff000c0cf003c703e
noncomputable def c2377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2377t⟩
theorem c2377t_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377t.values = true := by
  decide +kernel
noncomputable def c2377 : VerifiedNonhalting4 := ⟨c2377M,
  GhostNGram.check_neverHalts c2377M c2377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2377t_closed)⟩
noncomputable def c2378M : Machine 4 := unpackMachine4 4790399217
noncomputable def c2378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfc3fb3fe0fcc3fd0fc8ff000c0cf003c703e
noncomputable def c2378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2378t⟩
theorem c2378t_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378t.values = true := by
  decide +kernel
noncomputable def c2378 : VerifiedNonhalting4 := ⟨c2378M,
  GhostNGram.check_neverHalts c2378M c2378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2378t_closed)⟩
noncomputable def c2379M : Machine 4 := unpackMachine4 4793447217
noncomputable def c2379t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3f3fec3f83fe0fccff10fc8cf100c00f10fc703e
noncomputable def c2379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2379t⟩
theorem c2379t_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379t.values = true := by
  decide +kernel
noncomputable def c2379 : VerifiedNonhalting4 := ⟨c2379M,
  GhostNGram.check_neverHalts c2379M c2379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2379t_closed)⟩
noncomputable def c2380M : Machine 4 := unpackMachine4 8579047397
noncomputable def c2380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc3303c43f200cc30c3c30c0c00c000cf033f0c
noncomputable def c2380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33c00f303c3f3fccfcf3ffcfc0f
noncomputable def c2380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c2380tl c2380tr
noncomputable def c2380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2380t⟩
theorem c2380tl_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380tl.values = true := by
  decide +kernel
theorem c2380tr_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380tr.values = true := by
  decide +kernel
theorem c2380t_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c2380tl c2380tr (by decide +kernel) c2380tl_closed c2380tr_closed
noncomputable def c2380 : VerifiedNonhalting4 := ⟨c2380M,
  GhostNGram.check_neverHalts c2380M c2380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2380t_closed)⟩
noncomputable def c2381M : Machine 4 := unpackMachine4 8579119437
noncomputable def c2381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccd0f34f3c30f033c03c7cf03fc3f3000c3c3033c3ff0
noncomputable def c2381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33cff3f03ccf30fc83330fcc30f
noncomputable def c2381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2381tl c2381tr
noncomputable def c2381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2381t⟩
theorem c2381tl_closed : every (GhostNGram.checkLocal c2381M c2381S 1) c2381tl.values = true := by
  decide +kernel
theorem c2381tr_closed : every (GhostNGram.checkLocal c2381M c2381S 1) c2381tr.values = true := by
  decide +kernel
theorem c2381t_closed : every (GhostNGram.checkLocal c2381M c2381S 1) c2381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2381tl c2381tr (by decide +kernel) c2381tl_closed c2381tr_closed
noncomputable def c2381 : VerifiedNonhalting4 := ⟨c2381M,
  GhostNGram.check_neverHalts c2381M c2381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2381t_closed)⟩
noncomputable def c2382M : Machine 4 := unpackMachine4 8607847457
noncomputable def c2382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f23338ff133c7cf1ffc7c31fcc433c00c0c3c3cf00f1
noncomputable def c2382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33cff3f03ccf33f383330fcc30f
noncomputable def c2382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c2382tl c2382tr
noncomputable def c2382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2382t⟩
theorem c2382tl_closed : every (GhostNGram.checkLocal c2382M c2382S 1) c2382tl.values = true := by
  decide +kernel
theorem c2382tr_closed : every (GhostNGram.checkLocal c2382M c2382S 1) c2382tr.values = true := by
  decide +kernel
theorem c2382t_closed : every (GhostNGram.checkLocal c2382M c2382S 1) c2382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c2382tl c2382tr (by decide +kernel) c2382tl_closed c2382tr_closed
noncomputable def c2382 : VerifiedNonhalting4 := ⟨c2382M,
  GhostNGram.check_neverHalts c2382M c2382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2382t_closed)⟩
noncomputable def c2383M : Machine 4 := unpackMachine4 8620647457
noncomputable def c2383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbcf13fc7ff1fcf00f100c033c3cf0cf1
noncomputable def c2383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3f3333fccf0ff8ffef0f8cfef3fbffe
noncomputable def c2383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2383tl c2383tr
noncomputable def c2383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2383t⟩
theorem c2383tl_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383tl.values = true := by
  decide +kernel
theorem c2383tr_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383tr.values = true := by
  decide +kernel
theorem c2383t_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2383tl c2383tr (by decide +kernel) c2383tl_closed c2383tr_closed
noncomputable def c2383 : VerifiedNonhalting4 := ⟨c2383M,
  GhostNGram.check_neverHalts c2383M c2383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2383t_closed)⟩
noncomputable def c2384M : Machine 4 := unpackMachine4 9859119217
noncomputable def c2384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330cc0f23c37f0d0fc8c0df0340f100c0031003430d
noncomputable def c2384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccff03ff0ff33fff3003fcf33ccff330fccc0f
noncomputable def c2384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2384tl c2384tr
noncomputable def c2384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2384t⟩
theorem c2384tl_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384tl.values = true := by
  decide +kernel
theorem c2384tr_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384tr.values = true := by
  decide +kernel
theorem c2384t_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2384tl c2384tr (by decide +kernel) c2384tl_closed c2384tr_closed
noncomputable def c2384 : VerifiedNonhalting4 := ⟨c2384M,
  GhostNGram.check_neverHalts c2384M c2384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2384t_closed)⟩
noncomputable def c2385M : Machine 4 := unpackMachine4 9859135237
noncomputable def c2385tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333cc3cf30c0ccf033033cc3cfc3f3f0000c033f0ccfc3000c
noncomputable def c2385tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff3d03ff43f3dcfcf4ff3dc3cf4cf3d003c700f103cf7cf3d
noncomputable def c2385tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c2385tll c2385tlr
noncomputable def c2385trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3f203fcc03f2c0fc8c3f2cfff4fffd33ff7cffd0fff7fffd
noncomputable def c2385trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3c33cfccf3cf3cfcffccfff333fcfcff30ffcffff3
noncomputable def c2385tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200691) c2385trl c2385trr
noncomputable def c2385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200701) c2385tl c2385tr
noncomputable def c2385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2385t⟩
theorem c2385tll_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385tll.values = true := by
  decide +kernel
theorem c2385tlr_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385tlr.values = true := by
  decide +kernel
theorem c2385tl_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c2385tll c2385tlr (by decide +kernel) c2385tll_closed c2385tlr_closed
theorem c2385trl_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385trl.values = true := by
  decide +kernel
theorem c2385trr_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385trr.values = true := by
  decide +kernel
theorem c2385tr_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200691) c2385trl c2385trr (by decide +kernel) c2385trl_closed c2385trr_closed
theorem c2385t_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200701) c2385tl c2385tr (by decide +kernel) c2385tl_closed c2385tr_closed
noncomputable def c2385 : VerifiedNonhalting4 := ⟨c2385M,
  GhostNGram.check_neverHalts c2385M c2385S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2385t_closed)⟩
noncomputable def c2386M : Machine 4 := unpackMachine4 14979047237
noncomputable def c2386tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcb03f2c03c7f3cc003c7c0f1fc333c0cc3c333000c000c30030f0030f3cc
noncomputable def c2386tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffffffff0ffff33fffcfff3ffffffcfcff33ffcc0ff33cfcbf3f2c3fcc33ff
noncomputable def c2386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c2386tl c2386tr
noncomputable def c2386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2386t⟩
theorem c2386tl_closed : every (GhostNGram.checkLocal c2386M c2386S 2) c2386tl.values = true := by
  decide +kernel
theorem c2386tr_closed : every (GhostNGram.checkLocal c2386M c2386S 2) c2386tr.values = true := by
  decide +kernel
theorem c2386t_closed : every (GhostNGram.checkLocal c2386M c2386S 2) c2386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c2386tl c2386tr (by decide +kernel) c2386tl_closed c2386tr_closed
noncomputable def c2386 : VerifiedNonhalting4 := ⟨c2386M,
  GhostNGram.check_neverHalts c2386M c2386S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2386t_closed)⟩
noncomputable def c2387M : Machine 4 := unpackMachine4 14979055257
noncomputable def c2387tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccf3303cc3f300cc00c000cf030ccc
noncomputable def c2387tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf340cdc33400dc0c40f1c3c700d
noncomputable def c2387tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2387tll c2387tlr
noncomputable def c2387trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cfc8ff2ffcbcf203cb0f233c83f2
noncomputable def c2387trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff3fcfff333fc3ff
noncomputable def c2387tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2387trl c2387trr
noncomputable def c2387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c2387tl c2387tr
noncomputable def c2387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2387t⟩
theorem c2387tll_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387tll.values = true := by
  decide +kernel
theorem c2387tlr_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387tlr.values = true := by
  decide +kernel
theorem c2387tl_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2387tll c2387tlr (by decide +kernel) c2387tll_closed c2387tlr_closed
theorem c2387trl_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387trl.values = true := by
  decide +kernel
theorem c2387trr_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387trr.values = true := by
  decide +kernel
theorem c2387tr_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2387trl c2387trr (by decide +kernel) c2387trl_closed c2387trr_closed
theorem c2387t_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c2387tl c2387tr (by decide +kernel) c2387tl_closed c2387tr_closed
noncomputable def c2387 : VerifiedNonhalting4 := ⟨c2387M,
  GhostNGram.check_neverHalts c2387M c2387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2387t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part200
