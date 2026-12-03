import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part011
noncomputable def c276M : Machine 4 := unpackMachine4 14849889287
noncomputable def c276tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333003cc0cc3000cc0c330300c03030330000000030000030030c0
noncomputable def c276tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x301c0c040001c00073001ccc30c0cc0c033300c0cc30cccc
noncomputable def c276tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212160) c276tll c276tlr
noncomputable def c276trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3333d000c8033dc0cf4c33dc00f4c03d0cc073301000f7303d
noncomputable def c276trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3003fc0cfcc033303ccccf3033cb0cf2003cb00f2303c8ccf2
noncomputable def c276tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c276trl c276trr
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49921) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x330ccc00), c276t⟩
theorem c276tll_closed : every (GhostNGram.checkLocal c276M c276S 2) c276tll.values = true := by
  decide +kernel
theorem c276tlr_closed : every (GhostNGram.checkLocal c276M c276S 2) c276tlr.values = true := by
  decide +kernel
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 2) c276tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212160) c276tll c276tlr (by decide +kernel) c276tll_closed c276tlr_closed
theorem c276trl_closed : every (GhostNGram.checkLocal c276M c276S 2) c276trl.values = true := by
  decide +kernel
theorem c276trr_closed : every (GhostNGram.checkLocal c276M c276S 2) c276trr.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 2) c276tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c276trl c276trr (by decide +kernel) c276trl_closed c276trr_closed
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 2) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49921) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 17409889287
noncomputable def c277tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c0c0300c0c0f0300f000000003000cc00000c0
noncomputable def c277tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c0f3033cc03f300ccc03c3000cc0c3303ccc0
noncomputable def c277tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209088) c277tlll c277tllr
noncomputable def c277tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccc0330c0ccf0330f30c3c030330cccc3000cc
noncomputable def c277tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c040301c0c07000133333cccc000073001
noncomputable def c277tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199884) c277tlrl c277tlrr
noncomputable def c277tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208908) c277tll c277tlr
noncomputable def c277trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303d300f7c03d0c0f4003d0cc0733013cc07003d
noncomputable def c277trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf2000c8c0320c0c8333dc0cf4c33df0cf7333d
noncomputable def c277trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c277trll c277trlr
noncomputable def c277trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc033333cbccf20f3c80cf2303cbc0f20c3cb0cf2
noncomputable def c277trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0cff003f00cffccf3303cfc0f3333cc003f
noncomputable def c277trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c277trrl c277trrr
noncomputable def c277tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c277trl c277trr
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246529) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0xfcc3f0cc00), c277t⟩
theorem c277tlll_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tlll.values = true := by
  decide +kernel
theorem c277tllr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tllr.values = true := by
  decide +kernel
theorem c277tll_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209088) c277tlll c277tllr (by decide +kernel) c277tlll_closed c277tllr_closed
theorem c277tlrl_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tlrl.values = true := by
  decide +kernel
theorem c277tlrr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tlrr.values = true := by
  decide +kernel
theorem c277tlr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199884) c277tlrl c277tlrr (by decide +kernel) c277tlrl_closed c277tlrr_closed
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208908) c277tll c277tlr (by decide +kernel) c277tll_closed c277tlr_closed
theorem c277trll_closed : every (GhostNGram.checkLocal c277M c277S 2) c277trll.values = true := by
  decide +kernel
theorem c277trlr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277trlr.values = true := by
  decide +kernel
theorem c277trl_closed : every (GhostNGram.checkLocal c277M c277S 2) c277trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c277trll c277trlr (by decide +kernel) c277trll_closed c277trlr_closed
theorem c277trrl_closed : every (GhostNGram.checkLocal c277M c277S 2) c277trrl.values = true := by
  decide +kernel
theorem c277trrr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277trrr.values = true := by
  decide +kernel
theorem c277trr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c277trrl c277trrr (by decide +kernel) c277trrl_closed c277trrr_closed
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c277trl c277trr (by decide +kernel) c277trl_closed c277trr_closed
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 2) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246529) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 18689889287
noncomputable def c278tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c303c0c00c30330c00030300c0000003000cc000c0c0
noncomputable def c278tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330c3f300300ccc0303cc0c3300ccc0f33033cc0
noncomputable def c278tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3264) c278tlll c278tllr
noncomputable def c278tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cccc3330ccccf333330cc30333c0cc0c3300ccc
noncomputable def c278tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3301c0c04c301f0c04f001000070001cc0040301
noncomputable def c278tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212172) c278tlrl c278tlrr
noncomputable def c278tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c278tll c278tlr
noncomputable def c278trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3033dcc0f4f03d00cf4c03d3cc04003dc00f7c03d
noncomputable def c278trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f2300cbc032003c8f33df0cf4333dcccf40032
noncomputable def c278trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c278trll c278trlr
noncomputable def c278trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f3300cc3033cc0ccccf2f03c80cf2c33cbccf2
noncomputable def c278trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33f300fc033fc0cff3cf3cc3ccccf30f3cf003f
noncomputable def c278trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c278trrl c278trrr
noncomputable def c278tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c278trl c278trr
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209665) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0xfcc3f0cc00), c278t⟩
theorem c278tlll_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tlll.values = true := by
  decide +kernel
theorem c278tllr_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tllr.values = true := by
  decide +kernel
theorem c278tll_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3264) c278tlll c278tllr (by decide +kernel) c278tlll_closed c278tllr_closed
theorem c278tlrl_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tlrl.values = true := by
  decide +kernel
theorem c278tlrr_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tlrr.values = true := by
  decide +kernel
theorem c278tlr_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212172) c278tlrl c278tlrr (by decide +kernel) c278tlrl_closed c278tlrr_closed
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c278tll c278tlr (by decide +kernel) c278tll_closed c278tlr_closed
theorem c278trll_closed : every (GhostNGram.checkLocal c278M c278S 2) c278trll.values = true := by
  decide +kernel
theorem c278trlr_closed : every (GhostNGram.checkLocal c278M c278S 2) c278trlr.values = true := by
  decide +kernel
theorem c278trl_closed : every (GhostNGram.checkLocal c278M c278S 2) c278trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c278trll c278trlr (by decide +kernel) c278trll_closed c278trlr_closed
theorem c278trrl_closed : every (GhostNGram.checkLocal c278M c278S 2) c278trrl.values = true := by
  decide +kernel
theorem c278trrr_closed : every (GhostNGram.checkLocal c278M c278S 2) c278trrr.values = true := by
  decide +kernel
theorem c278trr_closed : every (GhostNGram.checkLocal c278M c278S 2) c278trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c278trrl c278trrr (by decide +kernel) c278trrl_closed c278trrr_closed
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c278trl c278trr (by decide +kernel) c278trl_closed c278trr_closed
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 2) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209665) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 21249889287
noncomputable def c279tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccc00c30330c00330000c0000003000cc000c0c0
noncomputable def c279tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300130330cccc00004330ccf300300ccc033330c
noncomputable def c279tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15552) c279tll c279tlr
noncomputable def c279trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3200cf4c33dcccf4c03d0cc073301000f7303d
noncomputable def c279trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3033f303ccccf3c00fcccf2003c8c0f2033c8c033
noncomputable def c279tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c279trl c279trr
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 769) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c279t⟩
theorem c279tll_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tll.values = true := by
  decide +kernel
theorem c279tlr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tlr.values = true := by
  decide +kernel
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15552) c279tll c279tlr (by decide +kernel) c279tll_closed c279tlr_closed
theorem c279trl_closed : every (GhostNGram.checkLocal c279M c279S 2) c279trl.values = true := by
  decide +kernel
theorem c279trr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279trr.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c279trl c279trr (by decide +kernel) c279trl_closed c279trr_closed
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 2) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 769) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 23809889287
noncomputable def c280tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf30330c00330000c0000003000cc00030c0
noncomputable def c280tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc004cccc00007330c0c033300c0cc30c0cc
noncomputable def c280tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212160) c280tll c280tlr
noncomputable def c280trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300cb333d000c8033d000f4c03dcc0f4c33d
noncomputable def c280trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0cfcccf3c00fcc033303c80cf2333c8c0f3
noncomputable def c280tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c280trl c280trr
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 769) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c280t⟩
theorem c280tll_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tll.values = true := by
  decide +kernel
theorem c280tlr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tlr.values = true := by
  decide +kernel
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212160) c280tll c280tlr (by decide +kernel) c280tll_closed c280tlr_closed
theorem c280trl_closed : every (GhostNGram.checkLocal c280M c280S 2) c280trl.values = true := by
  decide +kernel
theorem c280trr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280trr.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c280trl c280trr (by decide +kernel) c280trl_closed c280trr_closed
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 2) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 769) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 25089889287
noncomputable def c281tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330013333000010cc333cc00c030c0cc0330030c0cc3033000000003000003003cc0
noncomputable def c281tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3033f333cf003f300cc00f2033c8c0f3000c8c33dcccf7303d000f4c03d00cf4c032
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 769) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c281t⟩
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tl.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tr.values = true := by
  decide +kernel
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 2) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 769) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 2113889287
noncomputable def c282tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30301c000403013033000ccc033000010c03300c030300f00000000300000303300c
noncomputable def c282tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f000f303c800f2c03c8c033000c8303dcc0f4003d0cc073301c00f73032
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49921) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c282t⟩
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tl.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tr.values = true := by
  decide +kernel
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 2) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49921) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 3393889287
noncomputable def c283tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30301c000403013033000ccc033000010c03300c030300f00000000300000303300c
noncomputable def c283tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f000f303c800f2c03c8c033000c8303dcc0f4003d0cc073301c00f73032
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
noncomputable def c284M : Machine 4 := unpackMachine4 4673889287
noncomputable def c284tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30301c000403013033000ccc033000010c03300c030300f00000000300000303300c
noncomputable def c284tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f000f303c800f2c03c8c033000c8303dcc0f4003d0cc073301c00f73032
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49921) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c284t⟩
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tl.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tr.values = true := by
  decide +kernel
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 2) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49921) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 5953889287
noncomputable def c285tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30c040301c0c040001c0330c0ccc0007300c30300300c0030000000c000f000c030000cc
noncomputable def c285tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3000f300cc000f303c800f2c03c800330c0cb303d000cb003dccc04003d0c0f73032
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
noncomputable def c286M : Machine 4 := unpackMachine4 9793889287
noncomputable def c286tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0c04c00100c040001c0330c0ccc0007300c30300300c0030000000c000f000c030000cc
noncomputable def c286tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3000f300cc000fc03cb3032003c8c0f2000c8303dcc0f4003d0cc073301c00f70032
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49921) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c286t⟩
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 2) c286tl.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 2) c286tr.values = true := by
  decide +kernel
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 2) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49921) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 12353889287
noncomputable def c287tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf4c0cc00004030100300300c0000030003c00000cc
noncomputable def c287tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000f000ccc0330003f3032cc0f400320c0c800f2
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c287t⟩
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tl.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tr.values = true := by
  decide +kernel
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 2) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 14913889287
noncomputable def c288tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30301c000403013033000ccc033000010c03300c030300f00000000300000303300c
noncomputable def c288tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff003f303c800f2c03c8c033000c8303dcc0f4003d0cc073301c00f73032
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49921) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c288t⟩
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tl.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tr.values = true := by
  decide +kernel
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 2) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49921) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 17473889287
noncomputable def c289tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30301c000403013033000ccc033000010c03300c030300f00000000300000303300c
noncomputable def c289tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3003f300cc003fc03cb3032003c8c0f2000c8303dcc0f4003d0cc073301c00f43032
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49921) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c289t⟩
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tl.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tr.values = true := by
  decide +kernel
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 2) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49921) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 18753889287
noncomputable def c290tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300cc0300c0c00c033f0000000030003c00000c0
noncomputable def c290tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc301c00040301c0c0730ccc0330c0cc0c3300001
noncomputable def c290tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 204) c290tll c290tlr
noncomputable def c290trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0323c0f40032cc0c8303dccc04003dc00f7303d
noncomputable def c290trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300fc003fc00fc3033c03c8c0f2300cf3033
noncomputable def c290tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c290trl c290trr
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13057) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30ccc00), c290t⟩
theorem c290tll_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tll.values = true := by
  decide +kernel
theorem c290tlr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tlr.values = true := by
  decide +kernel
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 204) c290tll c290tlr (by decide +kernel) c290tll_closed c290tlr_closed
theorem c290trl_closed : every (GhostNGram.checkLocal c290M c290S 2) c290trl.values = true := by
  decide +kernel
theorem c290trr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290trr.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c290trl c290trr (by decide +kernel) c290trl_closed c290trr_closed
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 2) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13057) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 21313889287
noncomputable def c291tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x100c07300c00330c0cc00300c0c00000030003c000300c
noncomputable def c291tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fc00fc00f2303c8c033cc0f40032ccc04003d0c0f73032
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13057) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c291t⟩
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tl.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tr.values = true := by
  decide +kernel
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 2) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13057) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 23873889287
noncomputable def c292tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0400cc30330000100300300c0000030003c003300c
noncomputable def c292tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003f303c8c033000ff30320c0f7303d000c800f2
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c292t⟩
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tl.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tr.values = true := by
  decide +kernel
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 2) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 897889287
noncomputable def c293t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf033fc0ccc033000c800f2cc0cc000100c0400c00000030000c030003d
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3300), c293t⟩
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 2) c293t.values = true := by
  decide +kernel
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part011
