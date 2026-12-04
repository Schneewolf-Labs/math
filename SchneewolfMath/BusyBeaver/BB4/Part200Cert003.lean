import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part200
noncomputable def c263M : Machine 4 := unpackMachine4 7756647497
noncomputable def c263tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303fcc0cf0c33c00ff0c03c000c0c030000f0033c
noncomputable def c263tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc803f2c0fcb30f1003c700f10c3c40032
noncomputable def c263tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50172) c263tll c263tlr
noncomputable def c263trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c30c00f30030030f03ce0033b00ce00f38c3ce
noncomputable def c263trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc33f3fc30c33ccfc3cc30c0fc3c3f0c3fc3
noncomputable def c263tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12483) c263trl c263trr
noncomputable def c263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c263tl c263tr
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c263t⟩
theorem c263tll_closed : every (GhostNGram.checkLocal c263M c263S 2) c263tll.values = true := by
  decide +kernel
theorem c263tlr_closed : every (GhostNGram.checkLocal c263M c263S 2) c263tlr.values = true := by
  decide +kernel
theorem c263tl_closed : every (GhostNGram.checkLocal c263M c263S 2) c263tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50172) c263tll c263tlr (by decide +kernel) c263tll_closed c263tlr_closed
theorem c263trl_closed : every (GhostNGram.checkLocal c263M c263S 2) c263trl.values = true := by
  decide +kernel
theorem c263trr_closed : every (GhostNGram.checkLocal c263M c263S 2) c263trr.values = true := by
  decide +kernel
theorem c263tr_closed : every (GhostNGram.checkLocal c263M c263S 2) c263tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12483) c263trl c263trr (by decide +kernel) c263trl_closed c263trr_closed
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 2) c263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c263tl c263tr (by decide +kernel) c263tl_closed c263tr_closed
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 7759847497
noncomputable def c264tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3c73cf1cc3c400f10c3c40cf130cf0c03c00cf00330000c0c03030cc003fc
noncomputable def c264tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc333c3ccf0c33c00cfc033c0ccfcf30f30c30f30f300300f38c3ce0c30c0fc3
noncomputable def c264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c264tl c264tr
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 4 3 2 0xcc3300), c264t⟩
theorem c264tl_closed : every (GhostNGram.checkLocal c264M c264S 2) c264tl.values = true := by
  decide +kernel
theorem c264tr_closed : every (GhostNGram.checkLocal c264M c264S 2) c264tr.values = true := by
  decide +kernel
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 2) c264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c264tl c264tr (by decide +kernel) c264tl_closed c264tr_closed
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 7769447497
noncomputable def c265tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3c33fc0003c300f0ccf0000c0c030303c0c3f0
noncomputable def c265tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333f0c0fc033f0cf3c00cf0c33c03cf000fc
noncomputable def c265tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52284) c265tlll c265tllr
noncomputable def c265tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc7333103cc4033130ff00ffc33ff03331
noncomputable def c265tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c83ff1cffc433f1003c430f1cc3c733f1
noncomputable def c265tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212785) c265tlrl c265tlrr
noncomputable def c265tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c265tll c265tlr
noncomputable def c265trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330333f383003cc00cc3ce03338ccce00f380fce
noncomputable def c265trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0f3cc300f0f30c30fc0f3f030c30c3cc3
noncomputable def c265trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209667) c265trll c265trlr
noncomputable def c265trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c330fccc3c300f03f0c3fc3cff0f300f
noncomputable def c265trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3f33cf0ff3f3ccf0c33f30cf0f33c33cf
noncomputable def c265trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212751) c265trrl c265trrr
noncomputable def c265tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209859) c265trl c265trr
noncomputable def c265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c265tl c265tr
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c265t⟩
theorem c265tlll_closed : every (GhostNGram.checkLocal c265M c265S 2) c265tlll.values = true := by
  decide +kernel
theorem c265tllr_closed : every (GhostNGram.checkLocal c265M c265S 2) c265tllr.values = true := by
  decide +kernel
theorem c265tll_closed : every (GhostNGram.checkLocal c265M c265S 2) c265tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52284) c265tlll c265tllr (by decide +kernel) c265tlll_closed c265tllr_closed
theorem c265tlrl_closed : every (GhostNGram.checkLocal c265M c265S 2) c265tlrl.values = true := by
  decide +kernel
theorem c265tlrr_closed : every (GhostNGram.checkLocal c265M c265S 2) c265tlrr.values = true := by
  decide +kernel
theorem c265tlr_closed : every (GhostNGram.checkLocal c265M c265S 2) c265tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212785) c265tlrl c265tlrr (by decide +kernel) c265tlrl_closed c265tlrr_closed
theorem c265tl_closed : every (GhostNGram.checkLocal c265M c265S 2) c265tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c265tll c265tlr (by decide +kernel) c265tll_closed c265tlr_closed
theorem c265trll_closed : every (GhostNGram.checkLocal c265M c265S 2) c265trll.values = true := by
  decide +kernel
theorem c265trlr_closed : every (GhostNGram.checkLocal c265M c265S 2) c265trlr.values = true := by
  decide +kernel
theorem c265trl_closed : every (GhostNGram.checkLocal c265M c265S 2) c265trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209667) c265trll c265trlr (by decide +kernel) c265trll_closed c265trlr_closed
theorem c265trrl_closed : every (GhostNGram.checkLocal c265M c265S 2) c265trrl.values = true := by
  decide +kernel
theorem c265trrr_closed : every (GhostNGram.checkLocal c265M c265S 2) c265trrr.values = true := by
  decide +kernel
theorem c265trr_closed : every (GhostNGram.checkLocal c265M c265S 2) c265trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212751) c265trrl c265trrr (by decide +kernel) c265trrl_closed c265trrr_closed
theorem c265tr_closed : every (GhostNGram.checkLocal c265M c265S 2) c265tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209859) c265trl c265trr (by decide +kernel) c265trl_closed c265trr_closed
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 2) c265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c265tl c265tr (by decide +kernel) c265tl_closed c265tr_closed
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 7775847497
noncomputable def c266tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3c33cf0c03c00cf0c33c30fc00ff0000c0c03000fc0cff0
noncomputable def c266tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff100fcb30f103fc43ff133ff000f100ff0c3fc03ff030f1
noncomputable def c266tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49404) c266tll c266tlr
noncomputable def c266trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330c30cf0c3f03cfc0c30c333f3b300300f38c3ce03f380f03
noncomputable def c266trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff3c33cfccf3c3fcfcc03c30cf03f0c3fc3cff0f30cf
noncomputable def c266tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209859) c266trl c266trr
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c266t⟩
theorem c266tll_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tll.values = true := by
  decide +kernel
theorem c266tlr_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tlr.values = true := by
  decide +kernel
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49404) c266tll c266tlr (by decide +kernel) c266tll_closed c266tlr_closed
theorem c266trl_closed : every (GhostNGram.checkLocal c266M c266S 2) c266trl.values = true := by
  decide +kernel
theorem c266trr_closed : every (GhostNGram.checkLocal c266M c266S 2) c266trr.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209859) c266trl c266trr (by decide +kernel) c266trl_closed c266trr_closed
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 2) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 7782247497
noncomputable def c267tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0f3303c3c0f0c03c000c0c030f00c0303c
noncomputable def c267tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3c400f10c3c7f0fc0c3f330fc3c3f003fc
noncomputable def c267tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 828) c267tll c267tlr
noncomputable def c267tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc33cf00ffc03c30c33c00ff00303f0ff3feccff8f3fe30ffbf0f100fc803fe0cffb3003
noncomputable def c267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c267tl c267tr
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c267t⟩
theorem c267tll_closed : every (GhostNGram.checkLocal c267M c267S 2) c267tll.values = true := by
  decide +kernel
theorem c267tlr_closed : every (GhostNGram.checkLocal c267M c267S 2) c267tlr.values = true := by
  decide +kernel
theorem c267tl_closed : every (GhostNGram.checkLocal c267M c267S 2) c267tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 828) c267tll c267tlr (by decide +kernel) c267tll_closed c267tlr_closed
theorem c267tr_closed : every (GhostNGram.checkLocal c267M c267S 2) c267tr.values = true := by
  decide +kernel
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 2) c267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c267tl c267tr (by decide +kernel) c267tl_closed c267tr_closed
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 7788647497
noncomputable def c268tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c7f03200ff000f10c3c4033c0ccf0c03c000c0c030f00f3333c
noncomputable def c268tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33cf0cf0c30cf0c303f0cc3fef0ffb30fe3c0f830fe00ffb3003
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c268t⟩
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tl.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tr.values = true := by
  decide +kernel
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 2) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 7791847497
noncomputable def c269tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f100ff000f10c3c4033c000c0c030300f0c33c
noncomputable def c269tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc33c0fc30c33c30c300ff8c3fecc00f30c3
noncomputable def c269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c269tl c269tr
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c269t⟩
theorem c269tl_closed : every (GhostNGram.checkLocal c269M c269S 2) c269tl.values = true := by
  decide +kernel
theorem c269tr_closed : every (GhostNGram.checkLocal c269M c269S 2) c269tr.values = true := by
  decide +kernel
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 2) c269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c269tl c269tr (by decide +kernel) c269tl_closed c269tr_closed
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 7801447497
noncomputable def c270tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc03cf0cf3c303f0033c000c0c030300f0c33c
noncomputable def c270tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f203fc43ff1cffc430f103ff0cffc003c730f1
noncomputable def c270tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50172) c270tll c270tlr
noncomputable def c270trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333c30c30f30c30cf0ccffe00ff8c3fe03ffb3003
noncomputable def c270trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcf0cf3f33cf0ff3c30cf0ff0f3fc3cc03f30cf
noncomputable def c270tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4035) c270trl c270trr
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c270t⟩
theorem c270tll_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tll.values = true := by
  decide +kernel
theorem c270tlr_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tlr.values = true := by
  decide +kernel
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50172) c270tll c270tlr (by decide +kernel) c270tll_closed c270tlr_closed
theorem c270trl_closed : every (GhostNGram.checkLocal c270M c270S 2) c270trl.values = true := by
  decide +kernel
theorem c270trr_closed : every (GhostNGram.checkLocal c270M c270S 2) c270trr.values = true := by
  decide +kernel
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4035) c270trl c270trr (by decide +kernel) c270trl_closed c270trr_closed
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 2) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 7807847497
noncomputable def c271tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3c4c3fc003c430f100cf0c33c000c0c030300f003fc
noncomputable def c271tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33c3fc3cff0c30cf0c30f30c300ff8c3fecc00c0fc3
noncomputable def c271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c271tl c271tr
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c271t⟩
theorem c271tl_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tl.values = true := by
  decide +kernel
theorem c271tr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tr.values = true := by
  decide +kernel
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 2) c271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c271tl c271tr (by decide +kernel) c271tl_closed c271tr_closed
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 9027055497
noncomputable def c272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0f0c30d0fc8c0f0fc43fc03c43f000c00f003f000d
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c272t⟩
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  decide +kernel
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 9027063497
noncomputable def c273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0f0c0f20fc8c0f00340f10fc43fc00c00fc00c430d
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c273t⟩
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  decide +kernel
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 9027095497
noncomputable def c274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf0f0cc0f3c3c00d0c343fc00c00fc03c43f2
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c274t⟩
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  decide +kernel
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 9027103497
noncomputable def c275t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf303c3f20f0cf0f0c340f100343fc00c00fc00c40f2
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c275t⟩
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  decide +kernel
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 9027119497
noncomputable def c276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf303c0030f0cf0f0c340f100340fc00c03300ff03f2
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c276t⟩
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  decide +kernel
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 9027151497
noncomputable def c277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c833d30c8f320cc40f100c00fc0ff003d
noncomputable def c277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf033cccf0f3cc0f0fc8ff20f0cf0f
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c277t⟩
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tl.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tr.values = true := by
  decide +kernel
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 9027175497
noncomputable def c278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf303c3f20f0cf0f00f40f10fc40fc00c00f00ff033d
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c278t⟩
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  decide +kernel
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 9027183497
noncomputable def c279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf0f0cc0f3c3c03d0cf43fc00c00fc03c43f2
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c279t⟩
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  decide +kernel
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 9027191497
noncomputable def c280t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc0f0fc83c33c3c03d0cf43fc00c00fc03c40f2
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c280t⟩
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  decide +kernel
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 10313447497
noncomputable def c281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0f0c00e0c38c0f03c80f10fc43fc00c00fc00c43f2
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c281t⟩
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  decide +kernel
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 10326247497
noncomputable def c282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf0f0cc0f3c3c3f200383fc00c00fc03c430e
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c282t⟩
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  decide +kernel
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 10329447497
noncomputable def c283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf303c30e0f0cf0f0fc80f103c83fc00c00fc00c400e
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c283t⟩
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  decide +kernel
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 10358247497
noncomputable def c284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf303c33e0f0cf0f0fc80f10fc40fc00c00f00ff003e
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c284t⟩
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  decide +kernel
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 10361447497
noncomputable def c285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf0f0cc0f3c3c3f200f83fc00c00fc03c433e
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c285t⟩
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  decide +kernel
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 11587047497
noncomputable def c286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0c3c00f303cf0f000c0f10fc80fc00c03300ff03c3
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c286t⟩
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  decide +kernel
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 14156647497
noncomputable def c287tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c430f130ff3c3fc003c4f03c00ff3c030000c0c030000f303fc
noncomputable def c287tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcec033bc3f20003b000e00fcb03f23c3c7f0f1000c8c3f2
noncomputable def c287tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c287tll c287tlr
noncomputable def c287trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3003fc00f33ce3cf3bf3ce30f3bc3cef033803cec0f3833ce
noncomputable def c287trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ffcc3ff3fc33ff0fffc333f0fcfc3c030c0fc3c3f0c3fc3
noncomputable def c287tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 195) c287trl c287trr
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c287t⟩
theorem c287tll_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tll.values = true := by
  decide +kernel
theorem c287tlr_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tlr.values = true := by
  decide +kernel
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c287tll c287tlr (by decide +kernel) c287tll_closed c287tlr_closed
theorem c287trl_closed : every (GhostNGram.checkLocal c287M c287S 2) c287trl.values = true := by
  decide +kernel
theorem c287trr_closed : every (GhostNGram.checkLocal c287M c287S 2) c287trr.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 195) c287trl c287trr (by decide +kernel) c287trl_closed c287trr_closed
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 2) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 14159847497
noncomputable def c288tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f2003c4f0f1fc3c4f03c000c3c030cc0f003fc
noncomputable def c288tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff03f0cc0fff03fcf003ccf38f3cefcf3bf003
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c288t⟩
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tl.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tr.values = true := by
  decide +kernel
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 2) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 14188647497
noncomputable def c289tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc8f0f1fc3c7f032fc0f003fc000c3c0303c0f000f1
noncomputable def c289tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3fc0fc30c3fcf0ff3cffbf3fe3c3fbf0fe0cffbf003
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c289t⟩
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tl.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tr.values = true := by
  decide +kernel
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 2) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 14191847497
noncomputable def c290tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c400f13c3c7f03c000c3c0303c0f003fc
noncomputable def c290tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3fc30ff3c3fff0030cff8f3fefcff80fc3
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c290t⟩
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tl.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tr.values = true := by
  decide +kernel
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 2) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 14207847497
noncomputable def c291tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3c403f2fcff000f13c3c403fc0cff0f03c000c3c030fc0f0f3fc
noncomputable def c291tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff0ff03ffc3fff03f0c30ff3cffbf3fefc00cf0ff
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c291t⟩
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tl.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tr.values = true := by
  decide +kernel
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 2) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 15427079497
noncomputable def c292tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f20cfcb33cd3c03433cd3cf34c0f1f03c403fc000c30030003c7300d
noncomputable def c292tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffff3fff03ffccffff3ffcc0fff03ffc0033cfc8c00303f0c30ff
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c292t⟩
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tl.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tr.values = true := by
  decide +kernel
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 2) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 15427151497
noncomputable def c293t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fffc3fc03f203f0c30ff3c0f7f03d000c003fc003c7f032
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c293t⟩
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 2) c293t.values = true := by
  decide +kernel
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 15427183497
noncomputable def c294tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff430fd3c3f403fd003c40ff1000c003fc03ff0f03d
noncomputable def c294tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff03f0c30ff0cffc03f203ff43ffd3fff40ff2
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c294t⟩
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tl.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tr.values = true := by
  decide +kernel
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 2) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 15427199497
noncomputable def c295t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0x30ff00fc80fc3003c4003000ff0f03d
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c295t⟩
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 2) c295t.values = true := by
  decide +kernel
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 16726247497
noncomputable def c296tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f13c0c8c0fc00ff000f1cc0f00f3c000c3c0300c0f0cf3c
noncomputable def c296tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3fc0fc3cc0fc30ff3c00c33c33c03833ceccf3b33c3
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c296t⟩
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tl.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tr.values = true := by
  decide +kernel
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 2) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 16758247497
noncomputable def c297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbffc03c7c32f3f03fc00c00fc33f0ffc
noncomputable def c297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcc3ff3fbffe0f0fc3f
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c297t⟩
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tl.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tr.values = true := by
  decide +kernel
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 18006247497
noncomputable def c298tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f1003c4f0f1f03f3ff3c303f003fccfcf3cf3c0fcf00f3c000c3c03033cf0ff3c
noncomputable def c298tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0fc30ff03f0cf3c3fcf0f303f0cf0cf003fc00cf3ce0cf3b33cefcf3b33c3
noncomputable def c298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c298tl c298tr
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c298t⟩
theorem c298tl_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tl.values = true := by
  decide +kernel
theorem c298tr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tr.values = true := by
  decide +kernel
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 2) c298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c298tl c298tr (by decide +kernel) c298tl_closed c298tr_closed
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 18038247497
noncomputable def c299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf10fc7ffc03c4cf103f03fc00c30300fc0ffc
noncomputable def c299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcfff00c3c30ff8ffefff8c3f
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c299t⟩
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tl.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tr.values = true := by
  decide +kernel
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 20547047497
noncomputable def c300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0f0cc3f33fc0f100c00fc0ff03f2
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c300t⟩
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  decide +kernel
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 21827063497
noncomputable def c301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0f0c0f20fc8c3f03340f100343fc00c00fc00c43cd
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c301t⟩
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  decide +kernel
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 21827079497
noncomputable def c302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff30fc3c300fc0ff0f343f103343fc00c00fc03c43f2
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c302t⟩
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  decide +kernel
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 21827095497
noncomputable def c303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcc3f0fc83c33cfc0f103340fc00c03300ff03cd
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c303t⟩
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  decide +kernel
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 21827103497
noncomputable def c304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff30fc3f20f0cf3f0f340f103343fc00c00fc0cc40f2
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c304t⟩
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  decide +kernel
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 21827111497
noncomputable def c305tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x65f73824564ccf59b40000065382001197c5954000332fba1001001c5955159000b66d0010f8b2b91159332fdc4001038b2b9000465f7a9c000000006000040065a9c4564000f7100000003281
noncomputable def c305tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x8ab32f8df0010b665f5c00475997d7acb6b667afc08a8071933022b97c64ceb2df599ebfacb6000163c0003ee74030001166500c08ae7accca0000f8b328808a816ccca0000329d00c08a8003897
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14863522) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0xccf7accad99cbef97c4038b32fcf58f8b0716016c001601940018000), (unpackWindows 4 3 5 0x22a8ac80040000), c305t⟩
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tl.values = true := by
  decide +kernel
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tr.values = true := by
  decide +kernel
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 2) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14863522) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 21827119497
noncomputable def c306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff30fccff0c0c3cd0fc83c30fc43fc03c43f000c00f003f00cd
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c306t⟩
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  decide +kernel
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 21827159497
noncomputable def c307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3f20f0cc3f03c40fd00c00fc0ff03fd
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c307t⟩
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  decide +kernel
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 21827175497
noncomputable def c308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3c30ff43f230fc0f10fc40fc00c03f00ff00fd
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c308t⟩
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  decide +kernel
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 21827183497
noncomputable def c309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0fc83c330fc3f103f43fc00c00fc03c43fd
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c309t⟩
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  decide +kernel
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 21827191497
noncomputable def c310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3f20f0cc3f03c40fd00c00fc0ff03fd
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c310t⟩
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  decide +kernel
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 21827199497
noncomputable def c311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3f20f0cc3f03c40fd00c00fc0ff03fd
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c311t⟩
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  decide +kernel
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 23126247497
noncomputable def c312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcc3f0f383c33cfc0f10fc80fc00c03300ff00ce
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c312t⟩
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  decide +kernel
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 23129447497
noncomputable def c313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff30fc3ce0f0cf3f0fc80f103c83fc00c00fc0cc40ce
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c313t⟩
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  decide +kernel
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 23158247497
noncomputable def c314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3c303f83fe30fc0f10fc40fc00c03f00ff03f2
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c314t⟩
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  decide +kernel
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 23161447497
noncomputable def c315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0ff83c330fc3f10fc83fc00c00fc03c40fe
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c315t⟩
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  decide +kernel
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 24387047497
noncomputable def c316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffcc3f03fccff03c43f200c00fc0ff03c3
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c316t⟩
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  decide +kernel
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 143855277
noncomputable def c317t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f0c00c300f0c000e003c803f20000c03cd0003400cd000c400300003000cc003c40032
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c317t⟩
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 2) c317t.values = true := by
  decide +kernel
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 166255277
noncomputable def c318t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc303f0c03f200f340032000f800f100034000c000c030300033000cd
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c318t⟩
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 2) c318t.values = true := by
  decide +kernel
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 169455277
noncomputable def c319tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3703cd0c03430f1c003430cd003c700cc0c0c4c00c000c0c0300033300f1
noncomputable def c319tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f0c3fc303f0f03fe3030f0fc3c03f8003e003fb03f2c00c803f230fc803fe
noncomputable def c319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c319tl c319tr
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c319t⟩
theorem c319tl_closed : every (GhostNGram.checkLocal c319M c319S 2) c319tl.values = true := by
  decide +kernel
theorem c319tr_closed : every (GhostNGram.checkLocal c319M c319S 2) c319tr.values = true := by
  decide +kernel
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 2) c319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c319tl c319tr (by decide +kernel) c319tl_closed c319tr_closed
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 3971055297
noncomputable def c320t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03f20030c0fc30003403cd000c000cc003c40032
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c320t⟩
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 2) c320t.values = true := by
  decide +kernel
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 14211055297
noncomputable def c321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cdc3343cdc3c403103c40cd0f300cc333000c00c0c303030fcc
noncomputable def c321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0fcfc300fc0ff0f0c003c00f3f2c3c83f23fcb3c3
noncomputable def c321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c321tl c321tr
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c321t⟩
theorem c321tl_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tl.values = true := by
  decide +kernel
theorem c321tr_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tr.values = true := by
  decide +kernel
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c321tl c321tr (by decide +kernel) c321tl_closed c321tr_closed
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 18051055297
noncomputable def c322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf20fc80f203343cd33c8031c0c40cc00c000c0f300f1
noncomputable def c322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fc3c3300fc0300fc0ff
noncomputable def c322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c322tl c322tr
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c322t⟩
theorem c322tl_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tl.values = true := by
  decide +kernel
theorem c322tr_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tr.values = true := by
  decide +kernel
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c322tl c322tr (by decide +kernel) c322tl_closed c322tr_closed
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 134255457
noncomputable def c323t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c03cd00fc803ce003c430f1000c0c030003f0300d
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c323t⟩
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 2) c323t.values = true := by
  decide +kernel
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 137455457
noncomputable def c324t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfc30033803ce00f34300d0033403f20c3c43031003c4003c000c0c030003f0000d
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c324t⟩
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 2) c324t.values = true := by
  decide +kernel
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 140655457
noncomputable def c325t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfc300f3800c300038003200fc800ce0c03430f10003400fc000c0c030003c403cd
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c325t⟩
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 2) c325t.values = true := by
  decide +kernel
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 150255457
noncomputable def c326tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1001968740043239a1d02293645f900000003281451e00014368f54ef3bb0001039b234008a0003794000000006028f50000180a3d401ceec00045e6c8d0
noncomputable def c326tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xca740300011c9d00c0003239382022801cd8f808a4ef363e451e39b1515147de6c545451e000e6a51478e779a9451f79de6a40000065382
noncomputable def c326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81337505) c326tl c326tr
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xc8e6f3b8e779de601ce6c8de6c1cd801940018000), (unpackWindows 4 3 5 0x2288a3c0040000), c326t⟩
theorem c326tl_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tl.values = true := by
  decide +kernel
theorem c326tr_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tr.values = true := by
  decide +kernel
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 2) c326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81337505) c326tl c326tr (by decide +kernel) c326tl_closed c326tr_closed
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 153455457
noncomputable def c327tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333f0c0fc033f0cf3c30cf00f3c003f0c03c33fc0003c333c00030300c0c0f030fc0033c
noncomputable def c327tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf3c730f10f3c400f10fcc73f310c3c7333100cc433310c0c4c3fc03ff0cffccc0c40f31
noncomputable def c327tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c327tll c327tlr
noncomputable def c327trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf343ccdcf33730cd0033430cd033343f0d0cc37330d0c03733f10ffc73ff1cc0373f0d
noncomputable def c327trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f0ccfce00f0cc3ce3333803ce03f38c0ce00fc800cecff3733cd03f343fcd033c80cce
noncomputable def c327tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c327trl c327trr
noncomputable def c327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c327tl c327tr
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c327t⟩
theorem c327tll_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tll.values = true := by
  decide +kernel
theorem c327tlr_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tlr.values = true := by
  decide +kernel
theorem c327tl_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c327tll c327tlr (by decide +kernel) c327tll_closed c327tlr_closed
theorem c327trl_closed : every (GhostNGram.checkLocal c327M c327S 2) c327trl.values = true := by
  decide +kernel
theorem c327trr_closed : every (GhostNGram.checkLocal c327M c327S 2) c327trr.values = true := by
  decide +kernel
theorem c327tr_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c327trl c327trr (by decide +kernel) c327trl_closed c327trr_closed
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 2) c327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c327tl c327tr (by decide +kernel) c327tl_closed c327tr_closed
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 166255457
noncomputable def c328tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c7f0fc003c430f1003f030fc000c0c030f00c0f0fc
noncomputable def c328tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c33fe3cffbf3fe00f3403f20c034f00dfc03403fe
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c328t⟩
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tl.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tr.values = true := by
  decide +kernel
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 2) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 169455457
noncomputable def c329tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300d003c430f1cc3c400fc000c0c030300f33031
noncomputable def c329tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c03fe30ff803f20c33730cd00f34c0fe
noncomputable def c329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c329tl c329tr
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c329t⟩
theorem c329tl_closed : every (GhostNGram.checkLocal c329M c329S 2) c329tl.values = true := by
  decide +kernel
theorem c329tr_closed : every (GhostNGram.checkLocal c329M c329S 2) c329tr.values = true := by
  decide +kernel
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 2) c329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c329tl c329tr (by decide +kernel) c329tl_closed c329tr_closed
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 182255457
noncomputable def c330tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xc38e00544b5c6933000d97511331d005457504cc3801512d70e2de000013140000000000c01a4cc0000030031d5000002c30021a0000d314
noncomputable def c330tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x21a4c00003034b793000005010000000031404021a6515d3840002036515da0c38b0054577838e2c01515de1d50b00000501
noncomputable def c330tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 250199030385500) c330tll c330tlr
noncomputable def c330trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x86930d944c5d21a4c000364c4c38b00015e4538e2c00057914c38e1515ce2d0002115e1687400006515e1214cc38545738b4e38e1515ce2d
noncomputable def c330trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x17847200c021a0036514e000003147200cc7540001512e69330545739d40000003147020000115e11c08e2de0001514e
noncomputable def c330tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 337674623833189) c330trl c330trr
noncomputable def c330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 34362972701) c330tl c330tr
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 6 0x115e10036594570d94401510031400050000c0000), (unpackWindows 13 3 6 0xe2de4cc74021a31d50869338e38c38e4cc39a4cc38e2cc38b000200000), c330t⟩
theorem c330tll_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tll.values = true := by
  decide +kernel
theorem c330tlr_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tlr.values = true := by
  decide +kernel
theorem c330tl_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 250199030385500) c330tll c330tlr (by decide +kernel) c330tll_closed c330tlr_closed
theorem c330trl_closed : every (GhostNGram.checkLocal c330M c330S 2) c330trl.values = true := by
  decide +kernel
theorem c330trr_closed : every (GhostNGram.checkLocal c330M c330S 2) c330trr.values = true := by
  decide +kernel
theorem c330tr_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 337674623833189) c330trl c330trr (by decide +kernel) c330trl_closed c330trr_closed
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 2) c330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 34362972701) c330tl c330tr (by decide +kernel) c330tl_closed c330tr_closed
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 185455457
noncomputable def c331tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcffc00ff0c3fc03ff000fc000c0c030300f0c0fc
noncomputable def c331tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffc40ff10ffc433f1003c430f1cc3c733f1
noncomputable def c331tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208945) c331tll c331tlr
noncomputable def c331trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3733cd03f3403cdcc03430cdcc33433cd
noncomputable def c331trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c0ffe33ff803fe00fc80ff2303f8c3fe
noncomputable def c331tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212941) c331trl c331trr
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c331t⟩
theorem c331tll_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tll.values = true := by
  decide +kernel
theorem c331tlr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tlr.values = true := by
  decide +kernel
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208945) c331tll c331tlr (by decide +kernel) c331tll_closed c331tlr_closed
theorem c331trl_closed : every (GhostNGram.checkLocal c331M c331S 2) c331trl.values = true := by
  decide +kernel
theorem c331trr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331trr.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212941) c331trl c331trr (by decide +kernel) c331trl_closed c331trr_closed
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 2) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 191855457
noncomputable def c332t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c03cd00fc803fe003c430f1000c0c030003f0300d
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c332t⟩
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 2) c332t.values = true := by
  decide +kernel
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 134255477
noncomputable def c333t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c03f20c03803ce003c430f1000c0c030003f003cd
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c333t⟩
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 2) c333t.values = true := by
  decide +kernel
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 153455477
noncomputable def c334t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c03f20c038000d000c000fc003c403cd
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c334t⟩
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 2) c334t.values = true := by
  decide +kernel
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 156655477
noncomputable def c335t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc303f0c03f200038300e0003403cd000c000fc003c40032
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c335t⟩
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 2) c335t.values = true := by
  decide +kernel
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 182255477
noncomputable def c336t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0xfc300fc8303e003c40030003f003cd
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c336t⟩
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 2) c336t.values = true := by
  decide +kernel
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 188655477
noncomputable def c337t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c303e003f803cd000c000fc003c403f2
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c337t⟩
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 2) c337t.values = true := by
  decide +kernel
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 2691055497
noncomputable def c338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf373cdc0340cdc33703103c40fc00c003c0ff30f1
noncomputable def c338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf3cfcf303cccf0f3c3c3cf0cff20fcb3f2300cfc3
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c338t⟩
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tl.values = true := by
  decide +kernel
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tr.values = true := by
  decide +kernel
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 5251055497
noncomputable def c339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcb0f233cb3cdc3343cd03cb0f1c0c40f10ff003000f00fc00c40cd
noncomputable def c339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3cfcf3f0cf303c0cf333c00fcf0cfc3300cff2000f0030f0f00f
noncomputable def c339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c339tl c339tr
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c339t⟩
theorem c339tl_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tl.values = true := by
  decide +kernel
theorem c339tr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tr.values = true := by
  decide +kernel
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c339tl c339tr (by decide +kernel) c339tl_closed c339tr_closed
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 7811055497
noncomputable def c340tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa37802e76e68de6779db90010e9de87400000032810010019687400065d3ba10229974e370004172e9d00011bcba74008a000a6c40000000060008a000389402299729b128de0000281
noncomputable def c340tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x45225cb953d148ef2e54f022802e5cdd146972ee2b451bbcbb8ac08a67797374522000143c0000ca740300013b9d00d146973bcf20000e9dce091468005cf2451bbcef3c91468000e2b
noncomputable def c340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c340tl c340tr
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xde765cef3bc80b974ef974f797172e00ca00140018000), (unpackWindows 4 3 5 0x2288a340040000), c340t⟩
theorem c340tl_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tl.values = true := by
  decide +kernel
theorem c340tr_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tr.values = true := by
  decide +kernel
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 2) c340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c340tl c340tr (by decide +kernel) c340tl_closed c340tr_closed
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 9091055497
noncomputable def c341t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03c03f203f0c000d000c000fc003c403cd
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c341t⟩
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 2) c341t.values = true := by
  decide +kernel
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 11651055497
noncomputable def c342tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc73310ff0031c0c403c0cf00f000c03300fc00fc
noncomputable def c342tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3cb0cd0f373cdc03730dc3c43f1cfc40cd
noncomputable def c342tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c342tll c342tlr
noncomputable def c342trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc30f0c303cc0cf03000f0030fcb3f23fc8c03
noncomputable def c342trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cf3f3cf0f333c3cf303c30f3f0c00fc03f30f
noncomputable def c342tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13251) c342trl c342trr
noncomputable def c342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c342tl c342tr
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c342t⟩
theorem c342tll_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tll.values = true := by
  decide +kernel
theorem c342tlr_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tlr.values = true := by
  decide +kernel
theorem c342tl_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c342tll c342tlr (by decide +kernel) c342tll_closed c342tlr_closed
theorem c342trl_closed : every (GhostNGram.checkLocal c342M c342S 1) c342trl.values = true := by
  decide +kernel
theorem c342trr_closed : every (GhostNGram.checkLocal c342M c342S 1) c342trr.values = true := by
  decide +kernel
theorem c342tr_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13251) c342trl c342trr (by decide +kernel) c342trl_closed c342trr_closed
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c342tl c342tr (by decide +kernel) c342tl_closed c342tr_closed
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 14211055497
noncomputable def c343tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fcc0f3c3c00c3c3000f00fc
noncomputable def c343tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd3337ccd0f340cdc0c40f1c3c70cd
noncomputable def c343tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c343tll c343tlr
noncomputable def c343trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3300fc030f0cff2f3c83f2cfcbff2
noncomputable def c343trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccffff0cc3ff0ffcff
noncomputable def c343tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4035) c343trl c343trr
noncomputable def c343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c343tl c343tr
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c343t⟩
theorem c343tll_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tll.values = true := by
  decide +kernel
theorem c343tlr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tlr.values = true := by
  decide +kernel
theorem c343tl_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c343tll c343tlr (by decide +kernel) c343tll_closed c343tlr_closed
theorem c343trl_closed : every (GhostNGram.checkLocal c343M c343S 1) c343trl.values = true := by
  decide +kernel
theorem c343trr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343trr.values = true := by
  decide +kernel
theorem c343tr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4035) c343trl c343trr (by decide +kernel) c343trl_closed c343trr_closed
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c343tl c343tr (by decide +kernel) c343tl_closed c343tr_closed
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 18051055497
noncomputable def c344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c80cd0f34cf20ff303100c003c03f00f1
noncomputable def c344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff30ffc3f300fc030f0ccff
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c344t⟩
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tl.values = true := by
  decide +kernel
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tr.values = true := by
  decide +kernel
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 20611055497
noncomputable def c345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdc0c40f10fc40fc00c03f000f03fc
noncomputable def c345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3c333c83f2300cc3f
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c345t⟩
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tl.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tr.values = true := by
  decide +kernel
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 21891055497
noncomputable def c346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340f10fc43fc00c003c03f3031
noncomputable def c346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3c333c83f2300cc3f
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c346t⟩
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tl.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tr.values = true := by
  decide +kernel
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 24451055497
noncomputable def c347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf340f103343fc00c003c03f3031
noncomputable def c347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcc3f0fc8c030f0c0ff
noncomputable def c347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c347tl c347tr
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c347t⟩
theorem c347tl_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tl.values = true := by
  decide +kernel
theorem c347tr_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tr.values = true := by
  decide +kernel
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c347tl c347tr (by decide +kernel) c347tl_closed c347tr_closed
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 134271297
noncomputable def c348t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c303f0c00ce00fc8000e0000c00cd00f340031000c0000c003c400f2
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c348t⟩
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 2) c348t.values = true := by
  decide +kernel
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 134271437
noncomputable def c349t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c03f20003800ce003c400cd000c03030000f003cd
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c349t⟩
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 2) c349t.values = true := by
  decide +kernel
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 134271457
noncomputable def c350t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c03f20033800f1000c0003c0c0c403cd
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c350t⟩
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 2) c350t.values = true := by
  decide +kernel
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 1423871217
noncomputable def c351t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0xf003380fc300f340030003c403f2
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c351t⟩
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 2) c351t.values = true := by
  decide +kernel
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 14223871217
noncomputable def c352t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f0c003f0000c000e0033803c3003c800cd00f340031000c03030003c403f2
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c352t⟩
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 2) c352t.values = true := by
  decide +kernel
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 166271297
noncomputable def c353tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cd303c803cdc0334c0cdc0f3400f1c03c4300c000c03030c00c400cd
noncomputable def c353tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f0c3fc30cf0c0fc3c3f0c00fec03f8003ec0fc8c3f2c00f8c003
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c353t⟩
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 2) c353tl.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 2) c353tr.values = true := by
  decide +kernel
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 2) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 1411079277
noncomputable def c354t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c0fc30003c00c300fc8000300f0c00320033403cd003c400300003000310003400f2
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c354t⟩
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 2) c354t.values = true := by
  decide +kernel
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 1411079437
noncomputable def c355tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfcf0f00fcc3f003c00c0c30f0c0c3c
noncomputable def c355tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f10337ffc0ff33fc3ff00f1
noncomputable def c355tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c355tll c355tlr
noncomputable def c355trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c33fcbff20f0c3f2f3343cdcf373f2
noncomputable def c355trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3c0cfff0c00fc03c3cf
noncomputable def c355tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4035) c355trl c355trr
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c355t⟩
theorem c355tll_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tll.values = true := by
  decide +kernel
theorem c355tlr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tlr.values = true := by
  decide +kernel
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c355tll c355tlr (by decide +kernel) c355tll_closed c355tlr_closed
theorem c355trl_closed : every (GhostNGram.checkLocal c355M c355S 1) c355trl.values = true := by
  decide +kernel
theorem c355trr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355trr.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4035) c355trl c355trr (by decide +kernel) c355trl_closed c355trr_closed
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 1411079477
noncomputable def c356t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c03f203f0c03cd000c0003c003c43032
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c356t⟩
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 2) c356t.values = true := by
  decide +kernel
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 3974279217
noncomputable def c357t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0xcf000380fc300f340030003c403f2
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c357t⟩
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 2) c357t.values = true := by
  decide +kernel
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 4006279217
noncomputable def c358tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc800cd00f3400f1000c03030000c4000d
noncomputable def c358tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c0fc30003c00c300fc8003e0000c03c3
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c358t⟩
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tl.values = true := by
  decide +kernel
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tr.values = true := by
  decide +kernel
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 2) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 14211079277
noncomputable def c359tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300f2300c800f2c0f3700cd00f34c3cd3003400f1c03c4300c000c03030000c400cd
noncomputable def c359tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff00ff0ff0f0fc333f0c003f30f0c03c3c0f0f0003c0fc8c3f20c30c0fc3
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c359t⟩
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tl.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tr.values = true := by
  decide +kernel
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 2) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 14211079477
noncomputable def c360t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3fff0ff003fc03f203f0c30ff3c0c800f100f34f03c000c0303cfc0f3f032
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c360t⟩
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 2) c360t.values = true := by
  decide +kernel
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 15510279217
noncomputable def c361tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c43f13cc40f1c3c403130c733000c03303cc0331
noncomputable def c361tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcd03c8ccd0f373cd3c340cd0034c0d0c370cd
noncomputable def c361tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c361tll c361tlr
noncomputable def c361trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0c0c3000f0030c0f0ce0f38ff20fcb3f2033b3ce
noncomputable def c361trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff33f03ff0ff00ff03f0f0f3c33f0c33f
noncomputable def c361tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12483) c361trl c361trr
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c361t⟩
theorem c361tll_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tll.values = true := by
  decide +kernel
theorem c361tlr_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tlr.values = true := by
  decide +kernel
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c361tll c361tlr (by decide +kernel) c361tll_closed c361tlr_closed
theorem c361trl_closed : every (GhostNGram.checkLocal c361M c361S 1) c361trl.values = true := by
  decide +kernel
theorem c361trr_closed : every (GhostNGram.checkLocal c361M c361S 1) c361trr.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12483) c361trl c361trr (by decide +kernel) c361trl_closed c361trr_closed
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 15542279217
noncomputable def c362tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f130c40f1c3c4ff000c03f0cfc0031
noncomputable def c362tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f343cdcf370cd3fc4c0d0334ccd
noncomputable def c362tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c362tll c362tlr
noncomputable def c362trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003c3f83fecff8ff2c3c83f2cfc80fe
noncomputable def c362trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03fcf0cfc300fc0ff
noncomputable def c362tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c362trl c362trr
noncomputable def c362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c362tl c362tr
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c362t⟩
theorem c362tll_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tll.values = true := by
  decide +kernel
theorem c362tlr_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tlr.values = true := by
  decide +kernel
theorem c362tl_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c362tll c362tlr (by decide +kernel) c362tll_closed c362tlr_closed
theorem c362trl_closed : every (GhostNGram.checkLocal c362M c362S 1) c362trl.values = true := by
  decide +kernel
theorem c362trr_closed : every (GhostNGram.checkLocal c362M c362S 1) c362trr.values = true := by
  decide +kernel
theorem c362tr_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c362trl c362trr (by decide +kernel) c362trl_closed c362trr_closed
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c362tl c362tr (by decide +kernel) c362tl_closed c362tr_closed
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 16806279217
noncomputable def c363t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcc0ff03f0c303ecc0f8c03fcc0cb30cd00f3400f1000c0f0300c33403f2
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c363t⟩
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 2) c363t.values = true := by
  decide +kernel
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 1411135237
noncomputable def c364t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f0c0fcf00fc8c0f100ff433f200f3000cc0c330000c000c300303003000f1
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c364t⟩
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 2) c364t.values = true := by
  decide +kernel
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 2691135237
noncomputable def c365t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc303f3c03fd00fc833f20c33000f1000c3003030030c0f1
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c365t⟩
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 2) c365t.values = true := by
  decide +kernel
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 7811135237
noncomputable def c366tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32810000f95ca06b050dafcc8ac1596bf32115835f255c022a000e05008abe5781400000000602b0500001804560000143000035f2ba0
noncomputable def c366tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x40daf957001196be55c08abf2d7c20000329d00c0005ca740300000194e080004ae538200112b96a7515800036a94560d7e5aa408a806d7c2
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1074158237) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xd7e5f2bb5f2cb5e36bdf96806d95ca01940018000), (unpackWindows 4 3 5 0x22a8ac00040000), c366t⟩
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 2) c366tl.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 2) c366tr.values = true := by
  decide +kernel
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 2) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1074158237) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 10371135237
noncomputable def c367tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f00cfc33cf0c33c03cf000fc030f0cc3c000f0000c30030c03c00cf0
noncomputable def c367tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c330f0c00c33030c30c30000cc00303ff003fc30ff0cffc0c00c
noncomputable def c367tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c367tlll c367tllr
noncomputable def c367tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3303cc333303ccccf33330cc03330c0cc0033300cc0c3330ccc
noncomputable def c367tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc703f1003c700f1303c4cfcc0ff300fcc0cf3333ccc3f333fcc
noncomputable def c367tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50124) c367tlrl c367tlrr
noncomputable def c367tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53004) c367tll c367tlr
noncomputable def c367trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0ff4c3fdc3cf4cf3d00ff7033d30cf4cff103fc70ff100cf40f3d
noncomputable def c367trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccb3f3203ccb0f3233cc8c3320ccc80332c3ff4cffdc0ccb3332
noncomputable def c367trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c367trll c367trlr
noncomputable def c367trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc330cccc30ffcb3ff20330c0ff2c3fc833f2c0fc8c3f2ccfc8cff2
noncomputable def c367trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f3ccfcfc333ccccf03f3c3fc3cff0f0fc3cf30c0fc333f0c0ccf
noncomputable def c367trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15555) c367trrl c367trrr
noncomputable def c367tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c367trl c367trr
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 5 3 2 0x330ccc00), c367t⟩
theorem c367tlll_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tlll.values = true := by
  decide +kernel
theorem c367tllr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tllr.values = true := by
  decide +kernel
theorem c367tll_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c367tlll c367tllr (by decide +kernel) c367tlll_closed c367tllr_closed
theorem c367tlrl_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tlrl.values = true := by
  decide +kernel
theorem c367tlrr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tlrr.values = true := by
  decide +kernel
theorem c367tlr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50124) c367tlrl c367tlrr (by decide +kernel) c367tlrl_closed c367tlrr_closed
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53004) c367tll c367tlr (by decide +kernel) c367tll_closed c367tlr_closed
theorem c367trll_closed : every (GhostNGram.checkLocal c367M c367S 2) c367trll.values = true := by
  decide +kernel
theorem c367trlr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367trlr.values = true := by
  decide +kernel
theorem c367trl_closed : every (GhostNGram.checkLocal c367M c367S 2) c367trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c367trll c367trlr (by decide +kernel) c367trll_closed c367trlr_closed
theorem c367trrl_closed : every (GhostNGram.checkLocal c367M c367S 2) c367trrl.values = true := by
  decide +kernel
theorem c367trrr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367trrr.values = true := by
  decide +kernel
theorem c367trr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15555) c367trrl c367trrr (by decide +kernel) c367trrl_closed c367trrr_closed
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c367trl c367trr (by decide +kernel) c367trl_closed c367trr_closed
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 2) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 11651135237
noncomputable def c368tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f3033cc00f3030cccc33303ccc0330c00c00330000c000c30030c0030c0cc
noncomputable def c368tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3fc4cff130fc403f1c0fc40ff1c03c73fcc003c4cfcc03f330fcc0ff30c0f1
noncomputable def c368tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209868) c368tll c368tlr
noncomputable def c368trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33fc83ff203fc833f2ccfcb0ff2c0fc8cffd00fc80ffdc0ff4c3fdc3ff4c3f2
noncomputable def c368trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fcf33f3f3fc333f0c3fc303f3f3f0303f0ccf0303c0f0f030fc0f0fc3
noncomputable def c368tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c368trl c368trr
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x330ccc00), c368t⟩
theorem c368tll_closed : every (GhostNGram.checkLocal c368M c368S 2) c368tll.values = true := by
  decide +kernel
theorem c368tlr_closed : every (GhostNGram.checkLocal c368M c368S 2) c368tlr.values = true := by
  decide +kernel
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 2) c368tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209868) c368tll c368tlr (by decide +kernel) c368tll_closed c368tlr_closed
theorem c368trl_closed : every (GhostNGram.checkLocal c368M c368S 2) c368trl.values = true := by
  decide +kernel
theorem c368trr_closed : every (GhostNGram.checkLocal c368M c368S 2) c368trr.values = true := by
  decide +kernel
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 2) c368tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c368trl c368trr (by decide +kernel) c368trl_closed c368trr_closed
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 2) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 14211135237
noncomputable def c369tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff703fdc03c733cc003c4c0f1cc330c0cc0c333000c000c300303003033cc
noncomputable def c369tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fff33fff3fc333f0c3fc303fff33f203f0cc3f200fcb03f20cfcb0fc3
noncomputable def c369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c369tl c369tr
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c369t⟩
theorem c369tl_closed : every (GhostNGram.checkLocal c369M c369S 2) c369tl.values = true := by
  decide +kernel
theorem c369tr_closed : every (GhostNGram.checkLocal c369M c369S 2) c369tr.values = true := by
  decide +kernel
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 2) c369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c369tl c369tr (by decide +kernel) c369tl_closed c369tr_closed
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part200
