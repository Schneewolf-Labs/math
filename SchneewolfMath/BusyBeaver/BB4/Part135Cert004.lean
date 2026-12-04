import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part135
noncomputable def c850M : Machine 4 := unpackMachine4 15604995217
noncomputable def c850tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf00f3c330f0033c30cf0c03c0c0f0000c03030003c030f0
noncomputable def c850tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0073ff03ffc030013cfc0cff030fc033f0ccfc03ff0
noncomputable def c850tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c850tlll c850tllr
noncomputable def c850tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0343fc1cff04300d30f0433c1c030403c1c0f0733c1
noncomputable def c850tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f373ccd00f3703cd0c33730cdcfc3400cdc03343ccd
noncomputable def c850tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c850tlrl c850tlrr
noncomputable def c850tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c850tll c850tlr
noncomputable def c850trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ccb003200ccb033233f343fcdccf340fcdc3f373fcd
noncomputable def c850trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cf8c03e03cfb0f3ecfcc8003ec3cc8cf320fccb003e
noncomputable def c850trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c850trll c850trlr
noncomputable def c850trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc003f300fccf3f3000cc3c3c33fb03fec3ff8cfc3
noncomputable def c850trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffcc3ff03fff0fff333fc03ff303fc0cffc33ff03ff
noncomputable def c850trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196863) c850trrl c850trrr
noncomputable def c850tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196862) c850trl c850trr
noncomputable def c850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c850tl c850tr
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 5 3 2 0x330ccc00), c850t⟩
theorem c850tlll_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tlll.values = true := by
  decide +kernel
theorem c850tllr_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tllr.values = true := by
  decide +kernel
theorem c850tll_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c850tlll c850tllr (by decide +kernel) c850tlll_closed c850tllr_closed
theorem c850tlrl_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tlrl.values = true := by
  decide +kernel
theorem c850tlrr_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tlrr.values = true := by
  decide +kernel
theorem c850tlr_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c850tlrl c850tlrr (by decide +kernel) c850tlrl_closed c850tlrr_closed
theorem c850tl_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c850tll c850tlr (by decide +kernel) c850tll_closed c850tlr_closed
theorem c850trll_closed : every (GhostNGram.checkLocal c850M c850S 2) c850trll.values = true := by
  decide +kernel
theorem c850trlr_closed : every (GhostNGram.checkLocal c850M c850S 2) c850trlr.values = true := by
  decide +kernel
theorem c850trl_closed : every (GhostNGram.checkLocal c850M c850S 2) c850trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c850trll c850trlr (by decide +kernel) c850trll_closed c850trlr_closed
theorem c850trrl_closed : every (GhostNGram.checkLocal c850M c850S 2) c850trrl.values = true := by
  decide +kernel
theorem c850trrr_closed : every (GhostNGram.checkLocal c850M c850S 2) c850trrr.values = true := by
  decide +kernel
theorem c850trr_closed : every (GhostNGram.checkLocal c850M c850S 2) c850trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196863) c850trrl c850trrr (by decide +kernel) c850trrl_closed c850trrr_closed
theorem c850tr_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196862) c850trl c850trr (by decide +kernel) c850trl_closed c850trr_closed
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 2) c850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c850tl c850tr (by decide +kernel) c850tl_closed c850tr_closed
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 15608195217
noncomputable def c851tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303cdc033403cdcc034c0c10c03400cd00304f0f00c00430f0000c03030cc3c300c1
noncomputable def c851tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0ff003ff00ff3000c003ec00f8003f0cccb033230ccb00320cf3733cd00ccb3332
noncomputable def c851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c851tl c851tr
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c851t⟩
theorem c851tl_closed : every (GhostNGram.checkLocal c851M c851S 2) c851tl.values = true := by
  decide +kernel
theorem c851tr_closed : every (GhostNGram.checkLocal c851M c851S 2) c851tr.values = true := by
  decide +kernel
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 2) c851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c851tl c851tr (by decide +kernel) c851tl_closed c851tr_closed
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 15614595217
noncomputable def c852tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cd3f370cd30340cd0f34c010304cf000c0c30f3c30c1
noncomputable def c852tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffc30ccc300ff03ec00cf320ccb33200f80c3
noncomputable def c852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c852tl c852tr
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c852t⟩
theorem c852tl_closed : every (GhostNGram.checkLocal c852M c852S 1) c852tl.values = true := by
  decide +kernel
theorem c852tr_closed : every (GhostNGram.checkLocal c852M c852S 1) c852tr.values = true := by
  decide +kernel
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 1) c852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c852tl c852tr (by decide +kernel) c852tl_closed c852tr_closed
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 15617795217
noncomputable def c853t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff00303fcf320ccb332000f3cd30343cd030403033c3cf0c304fcd
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c853t⟩
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 1) c853t.values = true := by
  decide +kernel
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 15755395217
noncomputable def c854t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0ff00380320ccb00303340c13034cf000c0c3030043cd
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c854t⟩
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 1) c854t.values = true := by
  decide +kernel
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 15764995217
noncomputable def c855t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f03fc00e0f34332c00c0c13034cf000c0c3030040cd
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c855t⟩
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 1) c855t.values = true := by
  decide +kernel
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 15774595217
noncomputable def c856t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0ff000c332003b00303340c13034cf000c0c3030043cd
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c856t⟩
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 1) c856t.values = true := by
  decide +kernel
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 15787395217
noncomputable def c857tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccd0f340cdc304c0dc337cf03007c3000c0c3033c00c1
noncomputable def c857tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffc00c03fc0fcf3200f83323f34c32cccb03e
noncomputable def c857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c857tl c857tr
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c857t⟩
theorem c857tl_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tl.values = true := by
  decide +kernel
theorem c857tr_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tr.values = true := by
  decide +kernel
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 1) c857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c857tl c857tr (by decide +kernel) c857tl_closed c857tr_closed
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 15796995217
noncomputable def c858tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc013c07cf03fc3ff003c30f000c0c303cc0cf0
noncomputable def c858tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334f0d03370cdcf04fc1c304cc10f04c0d
noncomputable def c858tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c858tll c858tlr
noncomputable def c858trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00f03e0cfb33eccc8f32cf34fcd0cc803e
noncomputable def c858trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffc0fc33fc30f3c300ff33f
noncomputable def c858tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c858trl c858trr
noncomputable def c858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c858tl c858tr
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c858t⟩
theorem c858tll_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tll.values = true := by
  decide +kernel
theorem c858tlr_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tlr.values = true := by
  decide +kernel
theorem c858tl_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c858tll c858tlr (by decide +kernel) c858tll_closed c858tlr_closed
theorem c858trl_closed : every (GhostNGram.checkLocal c858M c858S 1) c858trl.values = true := by
  decide +kernel
theorem c858trr_closed : every (GhostNGram.checkLocal c858M c858S 1) c858trr.values = true := by
  decide +kernel
theorem c858tr_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c858trl c858trr (by decide +kernel) c858trl_closed c858trr_closed
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 1) c858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c858tl c858tr (by decide +kernel) c858tl_closed c858tr_closed
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 15806595217
noncomputable def c859tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0d3c34f010304cc13cc0cf000c0c300cc0c01
noncomputable def c859tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f03fc0c3c30c03f0cfb0030f3433200fb303
noncomputable def c859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c859tl c859tr
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c859t⟩
theorem c859tl_closed : every (GhostNGram.checkLocal c859M c859S 1) c859tl.values = true := by
  decide +kernel
theorem c859tr_closed : every (GhostNGram.checkLocal c859M c859S 1) c859tr.values = true := by
  decide +kernel
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 1) c859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c859tl c859tr (by decide +kernel) c859tl_closed c859tr_closed
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 15819395217
noncomputable def c860t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0ff00380320ccb00303340c13034cf000c0c3030043cd
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c860t⟩
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 1) c860t.values = true := by
  decide +kernel
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 15828995217
noncomputable def c861t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc332003b0030304c0d00c0cf030043cd
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c861t⟩
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 1) c861t.values = true := by
  decide +kernel
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 15851395217
noncomputable def c862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cdcf370c13034ccdf3c0c0100c3c3033c00c1
noncomputable def c862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff003c0fc0ff3cc803e30c8332cccb03e
noncomputable def c862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c862tl c862tr
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c862t⟩
theorem c862tl_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tl.values = true := by
  decide +kernel
theorem c862tr_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tr.values = true := by
  decide +kernel
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 1) c862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c862tl c862tr (by decide +kernel) c862tl_closed c862tr_closed
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 15860995217
noncomputable def c863tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf013fc3ff03004cf000c00f0c3c3cf0
noncomputable def c863tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd3034f0d33373c1c304cc10f04fc1
noncomputable def c863tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c863tll c863tlr
noncomputable def c863trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003c0f833eccf8f323f34332ccc803e
noncomputable def c863trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff33fc30f3c3c0fc0ff
noncomputable def c863tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c863trl c863trr
noncomputable def c863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c863tl c863tr
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c863t⟩
theorem c863tll_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tll.values = true := by
  decide +kernel
theorem c863tlr_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tlr.values = true := by
  decide +kernel
theorem c863tl_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c863tll c863tlr (by decide +kernel) c863tll_closed c863tlr_closed
theorem c863trl_closed : every (GhostNGram.checkLocal c863M c863S 1) c863trl.values = true := by
  decide +kernel
theorem c863trr_closed : every (GhostNGram.checkLocal c863M c863S 1) c863trr.values = true := by
  decide +kernel
theorem c863tr_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c863trl c863trr (by decide +kernel) c863trl_closed c863trr_closed
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 1) c863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c863tl c863tr (by decide +kernel) c863tl_closed c863tr_closed
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 15883395217
noncomputable def c864tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccd0f340cdc304c0dc337cf03007c3000c0c3033c00c1
noncomputable def c864tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fc03fc03b003c0ff3323cc8c323f340320cc800e
noncomputable def c864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c864tl c864tr
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c864t⟩
theorem c864tl_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tl.values = true := by
  decide +kernel
theorem c864tr_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tr.values = true := by
  decide +kernel
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 1) c864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c864tl c864tr (by decide +kernel) c864tl_closed c864tr_closed
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 15892995217
noncomputable def c865tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0133c3cf03007c3000c303030c3f30
noncomputable def c865tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf370cd3334f0dc304cc130340cd
noncomputable def c865tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c865tll c865tlr
noncomputable def c865trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330e003b00e0c3b3323f34c320cc8f32
noncomputable def c865trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff33f03ff03fcc0f0c300fc33f
noncomputable def c865tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c865trl c865trr
noncomputable def c865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c865tl c865tr
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c865t⟩
theorem c865tll_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tll.values = true := by
  decide +kernel
theorem c865tlr_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tlr.values = true := by
  decide +kernel
theorem c865tl_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c865tll c865tlr (by decide +kernel) c865tll_closed c865tlr_closed
theorem c865trl_closed : every (GhostNGram.checkLocal c865M c865S 1) c865trl.values = true := by
  decide +kernel
theorem c865trr_closed : every (GhostNGram.checkLocal c865M c865S 1) c865trr.values = true := by
  decide +kernel
theorem c865tr_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c865trl c865trr (by decide +kernel) c865trl_closed c865trr_closed
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 1) c865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c865tl c865tr (by decide +kernel) c865tl_closed c865tr_closed
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 15915395217
noncomputable def c866tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cdcf370c13034ccdf3c0c0100c3c3033c00c1
noncomputable def c866tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff003c0fc0ff3cc803e30c8332cccb03e
noncomputable def c866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c866tl c866tr
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c866t⟩
theorem c866tl_closed : every (GhostNGram.checkLocal c866M c866S 1) c866tl.values = true := by
  decide +kernel
theorem c866tr_closed : every (GhostNGram.checkLocal c866M c866S 1) c866tr.values = true := by
  decide +kernel
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 1) c866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c866tl c866tr (by decide +kernel) c866tl_closed c866tr_closed
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 15924995217
noncomputable def c867tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3007cf03fc3ff003c30f000c3c30fcc0cf0
noncomputable def c867tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3f04c0d3c343c103070c133073c1
noncomputable def c867tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c867tll c867tlr
noncomputable def c867trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf803ec0f833e0ccb332cf34fcd30c8f32
noncomputable def c867trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff03fcc0f0c3cf0f33f
noncomputable def c867tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c867trl c867trr
noncomputable def c867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c867tl c867tr
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c867t⟩
theorem c867tll_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tll.values = true := by
  decide +kernel
theorem c867tlr_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tlr.values = true := by
  decide +kernel
theorem c867tl_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c867tll c867tlr (by decide +kernel) c867tll_closed c867tlr_closed
theorem c867trl_closed : every (GhostNGram.checkLocal c867M c867S 1) c867trl.values = true := by
  decide +kernel
theorem c867trr_closed : every (GhostNGram.checkLocal c867M c867S 1) c867trr.values = true := by
  decide +kernel
theorem c867tr_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c867trl c867trr (by decide +kernel) c867trl_closed c867trr_closed
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c867tl c867tr (by decide +kernel) c867tl_closed c867tr_closed
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 15947395217
noncomputable def c868t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff300c03f00380320ccb00303340c13034cf000c0c3030043cd
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c868t⟩
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 1) c868t.values = true := by
  decide +kernel
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 15956995217
noncomputable def c869t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff003b003300cc0d0f34c0100c0cf00304332
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c869t⟩
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  decide +kernel
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 15979395217
noncomputable def c870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf34fcd3034ccd0f34c010304cf000c3c30f3c30c1
noncomputable def c870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcc0300ff03f00fb03e0ccb3323ccb003
noncomputable def c870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c870tl c870tr
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c870t⟩
theorem c870tl_closed : every (GhostNGram.checkLocal c870M c870S 1) c870tl.values = true := by
  decide +kernel
theorem c870tr_closed : every (GhostNGram.checkLocal c870M c870S 1) c870tr.values = true := by
  decide +kernel
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 1) c870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c870tl c870tr (by decide +kernel) c870tl_closed c870tr_closed
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 15988995217
noncomputable def c871tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307ff03004f0133c3cf000c00f0c3c0ff0
noncomputable def c871tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd3c34ccd0f34fc133043c1cf04c0d
noncomputable def c871tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c871tll c871tlr
noncomputable def c871trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0f33ec00cc0300fb03e0ccb3323cc833e
noncomputable def c871trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff03fc30f3c300ff33f
noncomputable def c871tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c871trl c871trr
noncomputable def c871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c871tl c871tr
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c871t⟩
theorem c871tll_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tll.values = true := by
  decide +kernel
theorem c871tlr_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tlr.values = true := by
  decide +kernel
theorem c871tl_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c871tll c871tlr (by decide +kernel) c871tll_closed c871tlr_closed
theorem c871trl_closed : every (GhostNGram.checkLocal c871M c871S 1) c871trl.values = true := by
  decide +kernel
theorem c871trr_closed : every (GhostNGram.checkLocal c871M c871S 1) c871trr.values = true := by
  decide +kernel
theorem c871tr_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c871trl c871trr (by decide +kernel) c871trl_closed c871trr_closed
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c871tl c871tr (by decide +kernel) c871tl_closed c871tr_closed
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 16068995217
noncomputable def c872tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd0f370c130340cdf3c0c0100c0c3033c00c1
noncomputable def c872tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff03300fc0ff3cc800e3f34332cccb00e
noncomputable def c872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c872tl c872tr
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c872t⟩
theorem c872tl_closed : every (GhostNGram.checkLocal c872M c872S 1) c872tl.values = true := by
  decide +kernel
theorem c872tr_closed : every (GhostNGram.checkLocal c872M c872S 1) c872tr.values = true := by
  decide +kernel
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 1) c872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c872tl c872tr (by decide +kernel) c872tl_closed c872tr_closed
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 16072195217
noncomputable def c873tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3343cdc304c0d03340013004cf000c0c30f3c00c1
noncomputable def c873tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffc03b03300ff3323ccb0323f340320cc800e
noncomputable def c873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c873tl c873tr
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c873t⟩
theorem c873tl_closed : every (GhostNGram.checkLocal c873M c873S 1) c873tl.values = true := by
  decide +kernel
theorem c873tr_closed : every (GhostNGram.checkLocal c873M c873S 1) c873tr.values = true := by
  decide +kernel
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 1) c873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c873tl c873tr (by decide +kernel) c873tl_closed c873tr_closed
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 16075395217
noncomputable def c874tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd0f370c130340cdf3c0c0100c0c3033c00c1
noncomputable def c874tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ff00ec0cc03fccc8f323f340320cc800e
noncomputable def c874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c874tl c874tr
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c874t⟩
theorem c874tl_closed : every (GhostNGram.checkLocal c874M c874S 1) c874tl.values = true := by
  decide +kernel
theorem c874tr_closed : every (GhostNGram.checkLocal c874M c874S 1) c874tr.values = true := by
  decide +kernel
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 1) c874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c874tl c874tr (by decide +kernel) c874tl_closed c874tr_closed
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 16078595217
noncomputable def c875tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd0f370c130340cdf3c0c0100c0c3033c00c1
noncomputable def c875tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fc033c0cc03f3cc800e3f34332cccb00e
noncomputable def c875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c875tl c875tr
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c875t⟩
theorem c875tl_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tl.values = true := by
  decide +kernel
theorem c875tr_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tr.values = true := by
  decide +kernel
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 1) c875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c875tl c875tr (by decide +kernel) c875tl_closed c875tr_closed
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 16084995217
noncomputable def c876tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3c030010c3c33c30cccc330f0330c00c30c30c0c030000c30030cc0c03c30
noncomputable def c876tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300cd303373c0dcc0343c0d0033430c1cc30700c10cc0400c130304300d
noncomputable def c876tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15361) c876tll c876tlr
noncomputable def c876trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303b0c0e000383332ccccb000ec0ccb33cd00cc8c3cd00f3703cd0cf34c332
noncomputable def c876trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300ff303ff033f030ff0c3f003fcc333000fcc033c0c38c30e330cf003f
noncomputable def c876tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 782) c876trl c876trr
noncomputable def c876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c876tl c876tr
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 5 3 2 0x330ccc00), c876t⟩
theorem c876tll_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tll.values = true := by
  decide +kernel
theorem c876tlr_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tlr.values = true := by
  decide +kernel
theorem c876tl_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15361) c876tll c876tlr (by decide +kernel) c876tll_closed c876tlr_closed
theorem c876trl_closed : every (GhostNGram.checkLocal c876M c876S 2) c876trl.values = true := by
  decide +kernel
theorem c876trr_closed : every (GhostNGram.checkLocal c876M c876S 2) c876trr.values = true := by
  decide +kernel
theorem c876tr_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 782) c876trl c876trr (by decide +kernel) c876trl_closed c876trr_closed
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 2) c876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c876tl c876tr (by decide +kernel) c876tl_closed c876tr_closed
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 16088195217
noncomputable def c877tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cdc334ccd30340c1c3040cdc007cf00007c3000c0c3033c0c01
noncomputable def c877tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff00ff00ec0cf03f3cc8332cccb0323f3403230c800e
noncomputable def c877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c877tl c877tr
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c877t⟩
theorem c877tl_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tl.values = true := by
  decide +kernel
theorem c877tr_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tr.values = true := by
  decide +kernel
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 1) c877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c877tl c877tr (by decide +kernel) c877tl_closed c877tr_closed
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 16091395217
noncomputable def c878tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf373cdc334c0d0334ccd0307cf03007c3000c0c3033c30c1
noncomputable def c878tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fc03fc03b033c0ff3323cc8c3200cb0320cc800e
noncomputable def c878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c878tl c878tr
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c878t⟩
theorem c878tl_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tl.values = true := by
  decide +kernel
theorem c878tr_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tr.values = true := by
  decide +kernel
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 1) c878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c878tl c878tr (by decide +kernel) c878tl_closed c878tr_closed
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 16094595217
noncomputable def c879tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccd0f340cdc304c0dc337cf03007c3000c0c3033c00c1
noncomputable def c879tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fc03fc0ccc33c0fc00ec03b3323f343323cc8033
noncomputable def c879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c879tl c879tr
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c879t⟩
theorem c879tl_closed : every (GhostNGram.checkLocal c879M c879S 1) c879tl.values = true := by
  decide +kernel
theorem c879tr_closed : every (GhostNGram.checkLocal c879M c879S 1) c879tr.values = true := by
  decide +kernel
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 1) c879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c879tl c879tr (by decide +kernel) c879tl_closed c879tr_closed
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 16100995217
noncomputable def c880tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd0f370c130340cdf3c0c0100c0c3033c00c1
noncomputable def c880tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff03300fc0ff3cc803e3f34332cccb03e
noncomputable def c880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c880tl c880tr
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c880t⟩
theorem c880tl_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tl.values = true := by
  decide +kernel
theorem c880tr_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tr.values = true := by
  decide +kernel
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 1) c880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c880tl c880tr (by decide +kernel) c880tl_closed c880tr_closed
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 16104195217
noncomputable def c881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd0f370c130340cdf3c0c0100c0c3033c00c1
noncomputable def c881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff03300fc0ff3cc803e3f34332cccb03e
noncomputable def c881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c881tl c881tr
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c881t⟩
theorem c881tl_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tl.values = true := by
  decide +kernel
theorem c881tr_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tr.values = true := by
  decide +kernel
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 1) c881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c881tl c881tr (by decide +kernel) c881tl_closed c881tr_closed
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 16107395217
noncomputable def c882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccd0f340cdc304c0dc337cf03007c3000c0c3033c00c1
noncomputable def c882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffc0cc03fc0fcf3200f83323f34c32cccb03e
noncomputable def c882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c882tl c882tr
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c882t⟩
theorem c882tl_closed : every (GhostNGram.checkLocal c882M c882S 1) c882tl.values = true := by
  decide +kernel
theorem c882tr_closed : every (GhostNGram.checkLocal c882M c882S 1) c882tr.values = true := by
  decide +kernel
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 1) c882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c882tl c882tr (by decide +kernel) c882tl_closed c882tr_closed
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 16110595217
noncomputable def c883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccd0f340cdc304c0dc337cf03007c3000c0c3033c00c1
noncomputable def c883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff30cc03fc0fc03ec0fb3323f343323ccb033
noncomputable def c883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c883tl c883tr
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c883t⟩
theorem c883tl_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tl.values = true := by
  decide +kernel
theorem c883tr_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tr.values = true := by
  decide +kernel
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 1) c883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c883tl c883tr (by decide +kernel) c883tl_closed c883tr_closed
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 16120195217
noncomputable def c884tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3703cdcc034c0c10c034c0cd00304f0f00c00430f0000c33030cc3c300c1
noncomputable def c884tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03fcc0ffc00ff003e300cc00ffcccc8c3320ccc803320cf3733cdc0cc8003e
noncomputable def c884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c884tl c884tr
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c884t⟩
theorem c884tl_closed : every (GhostNGram.checkLocal c884M c884S 2) c884tl.values = true := by
  decide +kernel
theorem c884tr_closed : every (GhostNGram.checkLocal c884M c884S 2) c884tr.values = true := by
  decide +kernel
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 2) c884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c884tl c884tr (by decide +kernel) c884tl_closed c884tr_closed
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 16139395217
noncomputable def c885tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd0f370c130340cdf3c0c0100c0c3033c00c1
noncomputable def c885tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ff00ec0cc03fccc8f323f340320cc800e
noncomputable def c885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c885tl c885tr
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c885t⟩
theorem c885tl_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tl.values = true := by
  decide +kernel
theorem c885tr_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tr.values = true := by
  decide +kernel
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 1) c885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c885tl c885tr (by decide +kernel) c885tl_closed c885tr_closed
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 16148995217
noncomputable def c886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cd03370cd30370c13304f0d3c07cf03004c3000c303033c00c1
noncomputable def c886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff0cfc0ffc3cf033cccc03f0c3800ec03b3323f343323ccb30e
noncomputable def c886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c886tl c886tr
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c886t⟩
theorem c886tl_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tl.values = true := by
  decide +kernel
theorem c886tr_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tr.values = true := by
  decide +kernel
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 1) c886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c886tl c886tr (by decide +kernel) c886tl_closed c886tr_closed
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 16171395217
noncomputable def c887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cdcf370c13034ccdf3c0c0100c3c3033c00c1
noncomputable def c887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff033c0fc0ff3cc803e30c8332cccb03e
noncomputable def c887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c887tl c887tr
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c887t⟩
theorem c887tl_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tl.values = true := by
  decide +kernel
theorem c887tr_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tr.values = true := by
  decide +kernel
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 1) c887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c887tl c887tr (by decide +kernel) c887tl_closed c887tr_closed
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 16180995217
noncomputable def c888tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf013fc3ff03004cf000c00f0c3c3cf0
noncomputable def c888tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd3034f0d33373c1c304cc10f04fc1
noncomputable def c888tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c888tll c888tlr
noncomputable def c888trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033c0f833eccf8f323f34332ccc803e
noncomputable def c888trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff33fc3cf3f3c0fc0ff
noncomputable def c888tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c888trl c888trr
noncomputable def c888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c888tl c888tr
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c888t⟩
theorem c888tll_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tll.values = true := by
  decide +kernel
theorem c888tlr_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tlr.values = true := by
  decide +kernel
theorem c888tl_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c888tll c888tlr (by decide +kernel) c888tll_closed c888tlr_closed
theorem c888trl_closed : every (GhostNGram.checkLocal c888M c888S 1) c888trl.values = true := by
  decide +kernel
theorem c888trr_closed : every (GhostNGram.checkLocal c888M c888S 1) c888trr.values = true := by
  decide +kernel
theorem c888tr_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c888trl c888trr (by decide +kernel) c888trl_closed c888trr_closed
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 1) c888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c888tl c888tr (by decide +kernel) c888tl_closed c888tr_closed
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 16196995217
noncomputable def c889tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cdcf370c13034ccdf3c0c0100c3c3033c00c1
noncomputable def c889tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff033c0fc0ff3cc800e30c8332cccb00e
noncomputable def c889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c889tl c889tr
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c889t⟩
theorem c889tl_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tl.values = true := by
  decide +kernel
theorem c889tr_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tr.values = true := by
  decide +kernel
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 1) c889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c889tl c889tr (by decide +kernel) c889tl_closed c889tr_closed
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 16200195217
noncomputable def c890tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33343cd03370c130370cd3007cf00007c3000c0c3033c00c1
noncomputable def c890tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff00ff00ec0cf03f3cc8332cccb0323f3403230c800e
noncomputable def c890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c890tl c890tr
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c890t⟩
theorem c890tl_closed : every (GhostNGram.checkLocal c890M c890S 1) c890tl.values = true := by
  decide +kernel
theorem c890tr_closed : every (GhostNGram.checkLocal c890M c890S 1) c890tr.values = true := by
  decide +kernel
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 1) c890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c890tl c890tr (by decide +kernel) c890tl_closed c890tr_closed
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 16203395217
noncomputable def c891tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccd0f340cdc304c0dc337cf03007c3000c0c3033c00c1
noncomputable def c891tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fc03fc03b033c0ff3323cc8c323f340320cc800e
noncomputable def c891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c891tl c891tr
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c891t⟩
theorem c891tl_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tl.values = true := by
  decide +kernel
theorem c891tr_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tr.values = true := by
  decide +kernel
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 1) c891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c891tl c891tr (by decide +kernel) c891tl_closed c891tr_closed
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 16206595217
noncomputable def c892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cdcf370c13034ccdf3c0c0100c3c3033c00c1
noncomputable def c892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fc033c0cf03f3cc800e30c8332cccb00e
noncomputable def c892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c892tl c892tr
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c892t⟩
theorem c892tl_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tl.values = true := by
  decide +kernel
theorem c892tr_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tr.values = true := by
  decide +kernel
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 1) c892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c892tl c892tr (by decide +kernel) c892tl_closed c892tr_closed
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 16216195217
noncomputable def c893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cdc334ccd30340c1c3040cdc007cf00007c3000c0c3033c0c01
noncomputable def c893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff00ff00ec0cf03f3cc8332cccb0323f3403230c800e
noncomputable def c893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c893tl c893tr
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c893t⟩
theorem c893tl_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tl.values = true := by
  decide +kernel
theorem c893tr_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tr.values = true := by
  decide +kernel
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 1) c893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c893tl c893tr (by decide +kernel) c893tl_closed c893tr_closed
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 16219395217
noncomputable def c894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf373cdc334c0d0334ccd0307cf03007c3000c0c3033c30c1
noncomputable def c894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fc03fc03b033c0ff3323cc8c3200cb0320cc800e
noncomputable def c894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c894tl c894tr
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c894t⟩
theorem c894tl_closed : every (GhostNGram.checkLocal c894M c894S 1) c894tl.values = true := by
  decide +kernel
theorem c894tr_closed : every (GhostNGram.checkLocal c894M c894S 1) c894tr.values = true := by
  decide +kernel
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 1) c894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c894tl c894tr (by decide +kernel) c894tl_closed c894tr_closed
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 16222595217
noncomputable def c895tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f37fcd0f34ccdf3373cdc304c010304cf000c3c30f3c0c0d
noncomputable def c895tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0fff0cf03330cf03fc03bf32003b332f0c83323cc8033
noncomputable def c895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c895tl c895tr
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c895t⟩
theorem c895tl_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tl.values = true := by
  decide +kernel
theorem c895tr_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tr.values = true := by
  decide +kernel
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 1) c895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c895tl c895tr (by decide +kernel) c895tl_closed c895tr_closed
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 16228995217
noncomputable def c896tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccd0f340cdc304c0dc337cf03007c3000c0c3033c00c1
noncomputable def c896tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffc0cc03fc0fcf3200f83323f34c32cccb03e
noncomputable def c896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c896tl c896tr
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c896t⟩
theorem c896tl_closed : every (GhostNGram.checkLocal c896M c896S 1) c896tl.values = true := by
  decide +kernel
theorem c896tr_closed : every (GhostNGram.checkLocal c896M c896S 1) c896tr.values = true := by
  decide +kernel
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 1) c896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c896tl c896tr (by decide +kernel) c896tl_closed c896tr_closed
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 16232195217
noncomputable def c897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cdcf370c13034ccdf3c0c0100c3c3033c00c1
noncomputable def c897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff033c0fc0ff3cc803e30c8332cccb03e
noncomputable def c897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c897tl c897tr
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c897t⟩
theorem c897tl_closed : every (GhostNGram.checkLocal c897M c897S 1) c897tl.values = true := by
  decide +kernel
theorem c897tr_closed : every (GhostNGram.checkLocal c897M c897S 1) c897tr.values = true := by
  decide +kernel
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 1) c897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c897tl c897tr (by decide +kernel) c897tl_closed c897tr_closed
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 16235395217
noncomputable def c898tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cdcf370c13034ccdf3c0c0100c3c3033c00c1
noncomputable def c898tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff033c0fc0ff3cc803e30c8332cccb03e
noncomputable def c898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c898tl c898tr
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c898t⟩
theorem c898tl_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tl.values = true := by
  decide +kernel
theorem c898tr_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tr.values = true := by
  decide +kernel
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 1) c898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c898tl c898tr (by decide +kernel) c898tl_closed c898tr_closed
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 16238595217
noncomputable def c899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cd3f37ccd3034ccd0f34c010304cf000c3c30f3c30c1
noncomputable def c899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fcc33c0fb033c0fcf32fcc833230cbc32ccc803e
noncomputable def c899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c899tl c899tr
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c899t⟩
theorem c899tl_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tl.values = true := by
  decide +kernel
theorem c899tr_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tr.values = true := by
  decide +kernel
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 1) c899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c899tl c899tr (by decide +kernel) c899tl_closed c899tr_closed
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 16244995217
noncomputable def c900tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330cd00f3700c10c03430cdcc3c33001000c0f0300c3c000c1
noncomputable def c900tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03fcc033300fc00ffc0cc8c33230f37303200cc8c03e
noncomputable def c900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197581) c900tl c900tr
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c900t⟩
theorem c900tl_closed : every (GhostNGram.checkLocal c900M c900S 2) c900tl.values = true := by
  decide +kernel
theorem c900tr_closed : every (GhostNGram.checkLocal c900M c900S 2) c900tr.values = true := by
  decide +kernel
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 2) c900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197581) c900tl c900tr (by decide +kernel) c900tl_closed c900tr_closed
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 16248195217
noncomputable def c901tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3030430c1003043001cc00700c1cf3c0f0f00f3c030f0000c0f030cc3c0fcf0
noncomputable def c901tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3333403cd0c337330d3033730cdcc0373cc10c034ccc1033070cc10f304330d
noncomputable def c901tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209089) c901tll c901tlr
noncomputable def c901trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0f8033ec00fb3332000f8c03e30cc80332c0ccb33cd30f3433cdcc0c83332
noncomputable def c901trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33fcccff303fc00ffc03fc0cff300fcccf3c00fcc03330cfb333e303cf033f
noncomputable def c901tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197438) c901trl c901trr
noncomputable def c901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197581) c901tl c901tr
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x330ccc00), c901t⟩
theorem c901tll_closed : every (GhostNGram.checkLocal c901M c901S 2) c901tll.values = true := by
  decide +kernel
theorem c901tlr_closed : every (GhostNGram.checkLocal c901M c901S 2) c901tlr.values = true := by
  decide +kernel
theorem c901tl_closed : every (GhostNGram.checkLocal c901M c901S 2) c901tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209089) c901tll c901tlr (by decide +kernel) c901tll_closed c901tlr_closed
theorem c901trl_closed : every (GhostNGram.checkLocal c901M c901S 2) c901trl.values = true := by
  decide +kernel
theorem c901trr_closed : every (GhostNGram.checkLocal c901M c901S 2) c901trr.values = true := by
  decide +kernel
theorem c901tr_closed : every (GhostNGram.checkLocal c901M c901S 2) c901tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197438) c901trl c901trr (by decide +kernel) c901trl_closed c901trr_closed
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 2) c901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197581) c901tl c901tr (by decide +kernel) c901tl_closed c901tr_closed
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 16254595217
noncomputable def c902tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30340c1c307cf000c3c3033c0c01
noncomputable def c902tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccbfcd30cb3cd3337ccd0f34fcd
noncomputable def c902tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c902tll c902tlr
noncomputable def c902tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ff0ff33ff03f33cfcf303fc0f3f0fb033c0f8f32fcc803e30fb0f3
noncomputable def c902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c902tl c902tr
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c902t⟩
theorem c902tll_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tll.values = true := by
  decide +kernel
theorem c902tlr_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tlr.values = true := by
  decide +kernel
theorem c902tl_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c902tll c902tlr (by decide +kernel) c902tll_closed c902tlr_closed
theorem c902tr_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tr.values = true := by
  decide +kernel
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 1) c902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c902tl c902tr (by decide +kernel) c902tl_closed c902tr_closed
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 16257795217
noncomputable def c903tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd30343cdcf340c100c0cf0f3c30c1
noncomputable def c903tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff30cfc3303fff320ccb3323ccb033
noncomputable def c903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c903tl c903tr
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c903t⟩
theorem c903tl_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tl.values = true := by
  decide +kernel
theorem c903tr_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tr.values = true := by
  decide +kernel
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 1) c903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c903tl c903tr (by decide +kernel) c903tl_closed c903tr_closed
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 16385795217
noncomputable def c904t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc332c0ccc0d00c0cf003043cd
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c904t⟩
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 1) c904t.values = true := by
  decide +kernel
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 16468995217
noncomputable def c905tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307ff03004f0133c3cf000c303030c0ff0
noncomputable def c905tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cdc334ccd0f34f0d3304fc130340cd
noncomputable def c905tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c905tll c905tlr
noncomputable def c905trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33330c3b30ec0cc00e0ccb3323ccb00e
noncomputable def c905trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc33fcfcc03fc0ff33f
noncomputable def c905tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c905trl c905trr
noncomputable def c905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c905tl c905tr
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c905t⟩
theorem c905tll_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tll.values = true := by
  decide +kernel
theorem c905tlr_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tlr.values = true := by
  decide +kernel
theorem c905tl_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c905tll c905tlr (by decide +kernel) c905tll_closed c905tlr_closed
theorem c905trl_closed : every (GhostNGram.checkLocal c905M c905S 1) c905trl.values = true := by
  decide +kernel
theorem c905trr_closed : every (GhostNGram.checkLocal c905M c905S 1) c905trr.values = true := by
  decide +kernel
theorem c905tr_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c905trl c905trr (by decide +kernel) c905trl_closed c905trr_closed
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 1) c905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c905tl c905tr (by decide +kernel) c905tl_closed c905tr_closed
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 16500995217
noncomputable def c906tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf013fc3ff03004cf000c00f0c3c3cf0
noncomputable def c906tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd3034f0d33373c1c304cc10f04fc1
noncomputable def c906tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c906tll c906tlr
noncomputable def c906trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033c0f833eccf8f323f34332ccc803e
noncomputable def c906trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff33fc3cf3f3c0fc0ff
noncomputable def c906tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c906trl c906trr
noncomputable def c906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c906tl c906tr
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c906t⟩
theorem c906tll_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tll.values = true := by
  decide +kernel
theorem c906tlr_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tlr.values = true := by
  decide +kernel
theorem c906tl_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c906tll c906tlr (by decide +kernel) c906tll_closed c906tlr_closed
theorem c906trl_closed : every (GhostNGram.checkLocal c906M c906S 1) c906trl.values = true := by
  decide +kernel
theorem c906trr_closed : every (GhostNGram.checkLocal c906M c906S 1) c906trr.values = true := by
  decide +kernel
theorem c906tr_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c906trl c906trr (by decide +kernel) c906trl_closed c906trr_closed
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 1) c906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c906tl c906tr (by decide +kernel) c906tl_closed c906tr_closed
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 16513795297
noncomputable def c907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303303fc33233cbcf20304c0d00c0cf0f0303cd
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c907t⟩
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  decide +kernel
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 16513795337
noncomputable def c908t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cc0ff0f3433233cbc0c030400c00c0cf03030c0d
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c908t⟩
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 1) c908t.values = true := by
  decide +kernel
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 16513795357
noncomputable def c909t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc33233cb0330304c0d00c0cf0f0303cd
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c909t⟩
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 1) c909t.values = true := by
  decide +kernel
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 16513795597
noncomputable def c910t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcffc0cccf2f3c80ff0f34c0df037c3c00c0cf00304332
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c910t⟩
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 1) c910t.values = true := by
  decide +kernel
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 16587395217
noncomputable def c911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf34fcd33340cdc3343cdc304c010304cf000c0c30f3c0c0d
noncomputable def c911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ff00ff03fc3ff00ec0ccf320ccb3320038cf3
noncomputable def c911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c911tl c911tr
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c911t⟩
theorem c911tl_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tl.values = true := by
  decide +kernel
theorem c911tr_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tr.values = true := by
  decide +kernel
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 1) c911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c911tl c911tr (by decide +kernel) c911tl_closed c911tr_closed
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 16596995217
noncomputable def c912tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307ff03004f0133c3cf000c303030c0ff0
noncomputable def c912tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f34ccd0f373cd3c340cd3304fc130370cd
noncomputable def c912tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c912tll c912tlr
noncomputable def c912trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cf033cccf0f3c03830eccc8f32003b30e
noncomputable def c912trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc33f3fcc03fc0ff33f
noncomputable def c912tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c912trl c912trr
noncomputable def c912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c912tl c912tr
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c912t⟩
theorem c912tll_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tll.values = true := by
  decide +kernel
theorem c912tlr_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tlr.values = true := by
  decide +kernel
theorem c912tl_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c912tll c912tlr (by decide +kernel) c912tll_closed c912tlr_closed
theorem c912trl_closed : every (GhostNGram.checkLocal c912M c912S 1) c912trl.values = true := by
  decide +kernel
theorem c912trr_closed : every (GhostNGram.checkLocal c912M c912S 1) c912trr.values = true := by
  decide +kernel
theorem c912tr_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c912trl c912trr (by decide +kernel) c912trl_closed c912trr_closed
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 1) c912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c912tl c912tr (by decide +kernel) c912tl_closed c912tr_closed
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 16619395217
noncomputable def c913tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf34fcd3034ccd0f34c010304cf000c3c30f3c30c1
noncomputable def c913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0fc0ffc3ff03ec0ccf320ccb33200f8cf3
noncomputable def c913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c913tl c913tr
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c913t⟩
theorem c913tl_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tl.values = true := by
  decide +kernel
theorem c913tr_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tr.values = true := by
  decide +kernel
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 1) c913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c913tl c913tr (by decide +kernel) c913tl_closed c913tr_closed
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 16628995217
noncomputable def c914tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307ff03004f0133c3cf000c00f0c3c0ff0
noncomputable def c914tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd3c34ccd0f34fc133043c1cf04c0d
noncomputable def c914tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c914tll c914tlr
noncomputable def c914trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33330cfb33ec0cc03e0ccb3323ccb03e
noncomputable def c914trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff03f33cf3f33fcf33f
noncomputable def c914tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c914trl c914trr
noncomputable def c914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c914tl c914tr
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c914t⟩
theorem c914tll_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tll.values = true := by
  decide +kernel
theorem c914tlr_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tlr.values = true := by
  decide +kernel
theorem c914tl_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c914tll c914tlr (by decide +kernel) c914tll_closed c914tlr_closed
theorem c914trl_closed : every (GhostNGram.checkLocal c914M c914S 1) c914trl.values = true := by
  decide +kernel
theorem c914trr_closed : every (GhostNGram.checkLocal c914M c914S 1) c914trr.values = true := by
  decide +kernel
theorem c914tr_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c914trl c914trr (by decide +kernel) c914trl_closed c914trr_closed
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c914tl c914tr (by decide +kernel) c914tl_closed c914tr_closed
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 16644995257
noncomputable def c915tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00cc000733f0cc3c033f03cfc000f0c03c33030000c0c0303c0c030f0
noncomputable def c915tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cd03f3403cd0c33730cdc0f3703c130f0730c1c030430c100f04c0cd
noncomputable def c915tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c915tll c915tlr
noncomputable def c915trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf320fcc80f32c0cc8c332c3cc83032cc0cb3fcd33f343fcd300c80332
noncomputable def c915trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303ff30fff00ff300fc00ff00ffc30cecc33b030e0c038030e30c3b003f
noncomputable def c915tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c915trl c915trr
noncomputable def c915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200653) c915tl c915tr
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c915t⟩
theorem c915tll_closed : every (GhostNGram.checkLocal c915M c915S 2) c915tll.values = true := by
  decide +kernel
theorem c915tlr_closed : every (GhostNGram.checkLocal c915M c915S 2) c915tlr.values = true := by
  decide +kernel
theorem c915tl_closed : every (GhostNGram.checkLocal c915M c915S 2) c915tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c915tll c915tlr (by decide +kernel) c915tll_closed c915tlr_closed
theorem c915trl_closed : every (GhostNGram.checkLocal c915M c915S 2) c915trl.values = true := by
  decide +kernel
theorem c915trr_closed : every (GhostNGram.checkLocal c915M c915S 2) c915trr.values = true := by
  decide +kernel
theorem c915tr_closed : every (GhostNGram.checkLocal c915M c915S 2) c915tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c915trl c915trr (by decide +kernel) c915trl_closed c915trr_closed
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 2) c915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200653) c915tl c915tr (by decide +kernel) c915tl_closed c915tr_closed
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 16644995357
noncomputable def c916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc01c3333ccc0333f03fc330c33c00f0c3c033000c3030ccc03f0
noncomputable def c916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff333830e3c38fce00383cd0cc83c10304cc13f04c0e
noncomputable def c916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c916tl c916tr
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c916t⟩
theorem c916tl_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tl.values = true := by
  decide +kernel
theorem c916tr_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tr.values = true := by
  decide +kernel
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 1) c916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c916tl c916tr (by decide +kernel) c916tl_closed c916tr_closed
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 16644995457
noncomputable def c917tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300f0f0f00cfc0f3f0003c300f0000c30030300c030f0
noncomputable def c917tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333cd30f0403cd0cf3730c100304c0c10c30403c1
noncomputable def c917tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208897) c917tll c917tlr
noncomputable def c917trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00e03cc83f32cfcc833320ff373fcd00ccb3332
noncomputable def c917trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3ff003fcc0ff00ffc30cecc038030e30c3b30ce
noncomputable def c917tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c917trl c917trr
noncomputable def c917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c917tl c917tr
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c917t⟩
theorem c917tll_closed : every (GhostNGram.checkLocal c917M c917S 2) c917tll.values = true := by
  decide +kernel
theorem c917tlr_closed : every (GhostNGram.checkLocal c917M c917S 2) c917tlr.values = true := by
  decide +kernel
theorem c917tl_closed : every (GhostNGram.checkLocal c917M c917S 2) c917tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208897) c917tll c917tlr (by decide +kernel) c917tll_closed c917tlr_closed
theorem c917trl_closed : every (GhostNGram.checkLocal c917M c917S 2) c917trl.values = true := by
  decide +kernel
theorem c917trr_closed : every (GhostNGram.checkLocal c917M c917S 2) c917trr.values = true := by
  decide +kernel
theorem c917tr_closed : every (GhostNGram.checkLocal c917M c917S 2) c917tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c917trl c917trr (by decide +kernel) c917trl_closed c917trr_closed
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 2) c917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c917tl c917tr (by decide +kernel) c917tl_closed c917tr_closed
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 16648195217
noncomputable def c918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd03070c13337cf000c3c3033c3001
noncomputable def c918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff303b03f03ff3323f34c320cc8f32
noncomputable def c918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c918tl c918tr
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c918t⟩
theorem c918tl_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tl.values = true := by
  decide +kernel
theorem c918tr_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tr.values = true := by
  decide +kernel
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 1) c918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c918tl c918tr (by decide +kernel) c918tl_closed c918tr_closed
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 16651395217
noncomputable def c919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd0f370c103370cd33c3cf000c0c30f0c00c1
noncomputable def c919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcc0e00ff03f0ccb3323f3703230c8f32
noncomputable def c919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c919tl c919tr
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c919t⟩
theorem c919tl_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tl.values = true := by
  decide +kernel
theorem c919tr_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tr.values = true := by
  decide +kernel
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c919tl c919tr (by decide +kernel) c919tl_closed c919tr_closed
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 16718595217
noncomputable def c920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc00c0ff3cc8332ccc8c0ecf370c10f37cf000c0cf00304fcd
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c920t⟩
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 1) c920t.values = true := by
  decide +kernel
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 16782595217
noncomputable def c921tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cdcf370cdc3040cd3337cf00007c3000c0c3033c00c1
noncomputable def c921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffc00c03fc0ff3323cc8c3200cb0320cc8c0e
noncomputable def c921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c921tl c921tr
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c921t⟩
theorem c921tl_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tl.values = true := by
  decide +kernel
theorem c921tr_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tr.values = true := by
  decide +kernel
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c921tl c921tr (by decide +kernel) c921tl_closed c921tr_closed
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 16846595217
noncomputable def c922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf373cd03370cd3337cf00307c3000c0c3033c30c1
noncomputable def c922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ff00300ff03fccc8f3200c8c320cc8c0e
noncomputable def c922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c922tl c922tr
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c922t⟩
theorem c922tl_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tl.values = true := by
  decide +kernel
theorem c922tr_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tr.values = true := by
  decide +kernel
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 1) c922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c922tl c922tr (by decide +kernel) c922tl_closed c922tr_closed
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 16910595217
noncomputable def c923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff00303fcc0eccc8f32000cfcd0f373cd030403033c3cf0c304332
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c923t⟩
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  decide +kernel
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 17038595217
noncomputable def c924tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd0f370c103370cd33c3cf000c0c30f0c00c1
noncomputable def c924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ff00300ff03fccc8f323f34c320cc8c0e
noncomputable def c924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c924tl c924tr
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c924t⟩
theorem c924tl_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tl.values = true := by
  decide +kernel
theorem c924tr_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tr.values = true := by
  decide +kernel
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 1) c924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c924tl c924tr (by decide +kernel) c924tl_closed c924tr_closed
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 17102595217
noncomputable def c925tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cd33343cd03340c1c3070cdc007cf00007c3000c0c3033c0c01
noncomputable def c925tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc0fc0ffc00cc0e000c03f003b3323cc8c3200cb0320ccb00e
noncomputable def c925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c925tl c925tr
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c925t⟩
theorem c925tl_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tl.values = true := by
  decide +kernel
theorem c925tr_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tr.values = true := by
  decide +kernel
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 1) c925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c925tl c925tr (by decide +kernel) c925tl_closed c925tr_closed
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 17166595217
noncomputable def c926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cdc304ccd0f37cf000c3c3033c00c1
noncomputable def c926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc00f03f03fcf3230c8332ccc8c0e
noncomputable def c926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c926tl c926tr
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c926t⟩
theorem c926tl_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tl.values = true := by
  decide +kernel
theorem c926tr_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tr.values = true := by
  decide +kernel
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 1) c926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c926tl c926tr (by decide +kernel) c926tl_closed c926tr_closed
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 17230595217
noncomputable def c927tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f34ccd0f373cdf3c00c100c3c3033c30c1
noncomputable def c927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03fc0fc0ff303b0030ccb3323cc8c03
noncomputable def c927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c927tl c927tr
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c927t⟩
theorem c927tl_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tl.values = true := by
  decide +kernel
theorem c927tr_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tr.values = true := by
  decide +kernel
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 1) c927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c927tl c927tr (by decide +kernel) c927tl_closed c927tr_closed
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 17358595217
noncomputable def c928tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd0f370c103370cd33c3cf000c0c30f0c00c1
noncomputable def c928tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ff03300ff03fccc8f323f34c320cc8c0e
noncomputable def c928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c928tl c928tr
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c928t⟩
theorem c928tl_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tl.values = true := by
  decide +kernel
theorem c928tr_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tr.values = true := by
  decide +kernel
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 1) c928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c928tl c928tr (by decide +kernel) c928tl_closed c928tr_closed
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 17422595217
noncomputable def c929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcdc3043cdcf34c0100c0cf0f3c00c1
noncomputable def c929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff00cf03303ff00eccc8f320038c0e
noncomputable def c929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c929tl c929tr
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c929t⟩
theorem c929tl_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tl.values = true := by
  decide +kernel
theorem c929tr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tr.values = true := by
  decide +kernel
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c929tl c929tr (by decide +kernel) c929tl_closed c929tr_closed
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 17486595217
noncomputable def c930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cdc304ccd0f37cf000c3c3033c00c1
noncomputable def c930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc0cf03f03fcf3230c8332ccc8c0e
noncomputable def c930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c930tl c930tr
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c930t⟩
theorem c930tl_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tl.values = true := by
  decide +kernel
theorem c930tr_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tr.values = true := by
  decide +kernel
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 1) c930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c930tl c930tr (by decide +kernel) c930tl_closed c930tr_closed
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 17550595217
noncomputable def c931tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd0f373cd3f340c100c0cf0f3c30c1
noncomputable def c931tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff30cfc3303fcc0eccc8f32fccb033
noncomputable def c931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c931tl c931tr
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c931t⟩
theorem c931tl_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tl.values = true := by
  decide +kernel
theorem c931tr_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tr.values = true := by
  decide +kernel
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 1) c931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c931tl c931tr (by decide +kernel) c931tl_closed c931tr_closed
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 17678595217
noncomputable def c932t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc0ec0cc3cd00c0cf00304332
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c932t⟩
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 1) c932t.values = true := by
  decide +kernel
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 17742595217
noncomputable def c933tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cb3cd3f34ccd0f073c10f370c1ffc00c1f3c0030f0c0cf03fc0cc1
noncomputable def c933tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0fc0f30fcc0ff3f3b30e3338c0eccc8f320c3b033
noncomputable def c933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c933tl c933tr
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c933t⟩
theorem c933tl_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tl.values = true := by
  decide +kernel
theorem c933tr_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tr.values = true := by
  decide +kernel
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 1) c933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c933tl c933tr (by decide +kernel) c933tl_closed c933tr_closed
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 17870595217
noncomputable def c934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcd30c8ccd0f373cdf3c00c100c3c3033c30c1
noncomputable def c934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ff333b033ccc8f323038cf3
noncomputable def c934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c934tl c934tr
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c934t⟩
theorem c934tl_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tl.values = true := by
  decide +kernel
theorem c934tr_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tr.values = true := by
  decide +kernel
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 1) c934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c934tl c934tr (by decide +kernel) c934tl_closed c934tr_closed
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 16660995257
noncomputable def c935tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd33370c100040c10337cf00033c3000c0c3033c300c
noncomputable def c935tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fc03f3cc8c0ec0fcc320cc8032cf34fcdc0cb332
noncomputable def c935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c935tl c935tr
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c935t⟩
theorem c935tl_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tl.values = true := by
  decide +kernel
theorem c935tr_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tr.values = true := by
  decide +kernel
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 1) c935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c935tl c935tr (by decide +kernel) c935tl_closed c935tr_closed
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 16660995357
noncomputable def c936tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd0000400c10033430f0000c030303c0c0000c
noncomputable def c936tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0c038003f300ff303200f3400320c0c80332
noncomputable def c936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c936tl c936tr
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c936t⟩
theorem c936tl_closed : every (GhostNGram.checkLocal c936M c936S 2) c936tl.values = true := by
  decide +kernel
theorem c936tr_closed : every (GhostNGram.checkLocal c936M c936S 2) c936tr.values = true := by
  decide +kernel
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 2) c936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c936tl c936tr (by decide +kernel) c936tl_closed c936tr_closed
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 16660995457
noncomputable def c937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3320038c0e30040c100c0cf000f03cd
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c937t⟩
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 1) c937t.values = true := by
  decide +kernel
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 16728195217
noncomputable def c938t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0cc8c0e000c00d00c0cf003043cd
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c938t⟩
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  decide +kernel
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 16792195217
noncomputable def c939tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33343cd033400dc0370cd0307cf00007c3000c0c3033c30c1
noncomputable def c939tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fc03f3038003c0fc332cccb0323f3403230c8f32
noncomputable def c939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c939tl c939tr
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c939t⟩
theorem c939tl_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tl.values = true := by
  decide +kernel
theorem c939tr_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tr.values = true := by
  decide +kernel
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 1) c939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c939tl c939tr (by decide +kernel) c939tl_closed c939tr_closed
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 16856195217
noncomputable def c940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccd0f340cd003700dc337cf00307c3000c0c3033c30c1
noncomputable def c940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff000c03fc0ff3323cc8c323f340320cc8c0e
noncomputable def c940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c940tl c940tr
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c940t⟩
theorem c940tl_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tl.values = true := by
  decide +kernel
theorem c940tr_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tr.values = true := by
  decide +kernel
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 1) c940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c940tl c940tr (by decide +kernel) c940tl_closed c940tr_closed
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 16920195217
noncomputable def c941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0cc8c0e000c00d00c0cf003043cd
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c941t⟩
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 1) c941t.values = true := by
  decide +kernel
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 17048195217
noncomputable def c942t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0cc8c0e000c00d00c0cf003043cd
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c942t⟩
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  decide +kernel
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 17112195217
noncomputable def c943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc334ccdc0370c100340cdc007cf00007c3000c0c3033c00c1
noncomputable def c943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff00fcc0e000f03fccc8c320cc8032cf34fcdc0c8f32
noncomputable def c943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c943tl c943tr
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c943t⟩
theorem c943tl_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tl.values = true := by
  decide +kernel
theorem c943tr_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tr.values = true := by
  decide +kernel
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c943tl c943tr (by decide +kernel) c943tl_closed c943tr_closed
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 17176195217
noncomputable def c944tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccd0f340cd003700dc337cf00307c3000c0c3033c30c1
noncomputable def c944tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fc03f3038003c0fc332cccb0323f3403230c8f32
noncomputable def c944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c944tl c944tr
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c944t⟩
theorem c944tl_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tl.values = true := by
  decide +kernel
theorem c944tr_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tr.values = true := by
  decide +kernel
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c944tl c944tr (by decide +kernel) c944tl_closed c944tr_closed
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 17240195217
noncomputable def c945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0cc8c0e000c00d00c0cf003043cd
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c945t⟩
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  decide +kernel
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 17368195217
noncomputable def c946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc334ccd003700d0337cf00307c3000c0c3033c30c1
noncomputable def c946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff00cc03fc0ff3323cc8c32cf34fcd0cc8c0e
noncomputable def c946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c946tl c946tr
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c946t⟩
theorem c946tl_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tl.values = true := by
  decide +kernel
theorem c946tr_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tr.values = true := by
  decide +kernel
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c946tl c946tr (by decide +kernel) c946tl_closed c946tr_closed
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 17432195217
noncomputable def c947tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf370cd333700dc30400d0334c01000700133c003030c3c30f3c00c1
noncomputable def c947tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc0fc0ff00cf00e303803f3cc8332cccb0323f3403230c800e
noncomputable def c947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c947tl c947tr
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c947t⟩
theorem c947tl_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tl.values = true := by
  decide +kernel
theorem c947tr_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tr.values = true := by
  decide +kernel
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c947tl c947tr (by decide +kernel) c947tl_closed c947tr_closed
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 17496195217
noncomputable def c948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3400dc034ccdf3c00c100c3c3033c30c1
noncomputable def c948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc033c0fc0ffccc8f323f34c320cc8c0e
noncomputable def c948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c948tl c948tr
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c948t⟩
theorem c948tl_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tl.values = true := by
  decide +kernel
theorem c948tr_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tr.values = true := by
  decide +kernel
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 1) c948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c948tl c948tr (by decide +kernel) c948tl_closed c948tr_closed
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 17560195217
noncomputable def c949t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3303fcc0e00ccc3300343cd00c0cf00304332
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c949t⟩
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  decide +kernel
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 17688195217
noncomputable def c950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d03043c100343f000c00f033c0ff0
noncomputable def c950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff03cc3f303fcfce0cc8c0e3338033
noncomputable def c950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c950tl c950tr
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c950t⟩
theorem c950tl_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tl.values = true := by
  decide +kernel
theorem c950tr_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tr.values = true := by
  decide +kernel
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c950tl c950tr (by decide +kernel) c950tl_closed c950tr_closed
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 17752195217
noncomputable def c951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0cc8c0e00cc00d00c0cf003043cd
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c951t⟩
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  decide +kernel
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 17880195217
noncomputable def c952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3f303fc0333338fce03cc3320c343cd030403033c0ff00034c0e
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c952t⟩
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 1) c952t.values = true := by
  decide +kernel
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 16667395217
noncomputable def c953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cd3f34ccd03370cd0f37cf00307c3000c0c3033c30c1
noncomputable def c953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff303803fc0fcf320038332c0c8c32cccb00e
noncomputable def c953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c953tl c953tr
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c953t⟩
theorem c953tl_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tl.values = true := by
  decide +kernel
theorem c953tr_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tr.values = true := by
  decide +kernel
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 1) c953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c953tl c953tr (by decide +kernel) c953tl_closed c953tr_closed
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 16670595217
noncomputable def c954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cdc304ccd0f37cf000c3c3033c00c1
noncomputable def c954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff00ff03f03fcf3230c8332ccc8c0e
noncomputable def c954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c954tl c954tr
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c954t⟩
theorem c954tl_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tl.values = true := by
  decide +kernel
theorem c954tr_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tr.values = true := by
  decide +kernel
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 1) c954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c954tl c954tr (by decide +kernel) c954tl_closed c954tr_closed
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 16676995217
noncomputable def c955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cdc304ccd0f37cf000c3c3033c00c1
noncomputable def c955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03f03fcf3230c8332ccc8c3e
noncomputable def c955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c955tl c955tr
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c955t⟩
theorem c955tl_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tl.values = true := by
  decide +kernel
theorem c955tr_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tr.values = true := by
  decide +kernel
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c955tl c955tr (by decide +kernel) c955tl_closed c955tr_closed
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 16680195217
noncomputable def c956t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc33230f80c100c0cf0f0043cd
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c956t⟩
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 1) c956t.values = true := by
  decide +kernel
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 16683395217
noncomputable def c957tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cd3f34ccdf3343cdf3c00c100c3c3033c30c1
noncomputable def c957tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcc3ec0fc0ffccc8f3230cbc320ccbf32
noncomputable def c957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c957tl c957tr
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c957t⟩
theorem c957tl_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tl.values = true := by
  decide +kernel
theorem c957tr_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tr.values = true := by
  decide +kernel
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 1) c957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c957tl c957tr (by decide +kernel) c957tl_closed c957tr_closed
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 16814595217
noncomputable def c958tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf34fcd3337ccd0f370010304cf000c3c30f3c30c1
noncomputable def c958tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcc3ef00f03fccc8f3230cbc320ccbf32
noncomputable def c958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c958tl c958tr
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c958t⟩
theorem c958tl_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tl.values = true := by
  decide +kernel
theorem c958tr_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tr.values = true := by
  decide +kernel
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 1) c958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c958tl c958tr (by decide +kernel) c958tl_closed c958tr_closed
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 16878595217
noncomputable def c959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cdcf34ccd03370cdf337cf00307c3000c0c3033c30c1
noncomputable def c959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fc03f30fbc03c0ff3323cc8c32ff370320ccbf32
noncomputable def c959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c959tl c959tr
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c959t⟩
theorem c959tl_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tl.values = true := by
  decide +kernel
theorem c959tr_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tr.values = true := by
  decide +kernel
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 1) c959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c959tl c959tr (by decide +kernel) c959tl_closed c959tr_closed
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 16942595217
noncomputable def c960tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd0f373cd3f340c100c0cf0f3c30c1
noncomputable def c960tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc00fc0303fcc3eccc8f32fcc8003
noncomputable def c960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c960tl c960tr
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c960t⟩
theorem c960tl_closed : every (GhostNGram.checkLocal c960M c960S 1) c960tl.values = true := by
  decide +kernel
theorem c960tr_closed : every (GhostNGram.checkLocal c960M c960S 1) c960tr.values = true := by
  decide +kernel
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 1) c960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c960tl c960tr (by decide +kernel) c960tl_closed c960tr_closed
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 17134595217
noncomputable def c961tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc100070013004cf000c0c30f0c3cf0
noncomputable def c961tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf34ccd0f340cd003700d30370cd
noncomputable def c961tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c961tll c961tlr
noncomputable def c961trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f8f3200f833200cb03230cb332
noncomputable def c961trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03f03ffc03000f003300c03f
noncomputable def c961tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c961trl c961trr
noncomputable def c961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c961tl c961tr
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c961t⟩
theorem c961tll_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tll.values = true := by
  decide +kernel
theorem c961tlr_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tlr.values = true := by
  decide +kernel
theorem c961tl_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c961tll c961tlr (by decide +kernel) c961tll_closed c961tlr_closed
theorem c961trl_closed : every (GhostNGram.checkLocal c961M c961S 1) c961trl.values = true := by
  decide +kernel
theorem c961trr_closed : every (GhostNGram.checkLocal c961M c961S 1) c961trr.values = true := by
  decide +kernel
theorem c961tr_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c961trl c961trr (by decide +kernel) c961trl_closed c961trr_closed
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 1) c961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c961tl c961tr (by decide +kernel) c961tl_closed c961tr_closed
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 17198595217
noncomputable def c962t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3ef00c3cd00c0cf00304332
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c962t⟩
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 1) c962t.values = true := by
  decide +kernel
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 17262595217
noncomputable def c963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f37fcdf3343cdcf340c1c304cf000c3c30f3c0ccd
noncomputable def c963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffc0fcc3ff0fff3230fb332f0c83323ccbc03
noncomputable def c963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c963tl c963tr
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c963t⟩
theorem c963tl_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tl.values = true := by
  decide +kernel
theorem c963tr_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tr.values = true := by
  decide +kernel
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 1) c963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c963tl c963tr (by decide +kernel) c963tl_closed c963tr_closed
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 17390595217
noncomputable def c964tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cd3f34ccdf3343cdf3c00c100c3c3033c30c1
noncomputable def c964tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ffc33c0fc0ff3ccbf3230c8332ccc8c3e
noncomputable def c964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c964tl c964tr
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c964t⟩
theorem c964tl_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tl.values = true := by
  decide +kernel
theorem c964tr_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tr.values = true := by
  decide +kernel
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 1) c964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c964tl c964tr (by decide +kernel) c964tl_closed c964tr_closed
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 17454595217
noncomputable def c965t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3ef0fbc3303043cd00c0cf0f004332
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c965t⟩
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 1) c965t.values = true := by
  decide +kernel
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 17518595217
noncomputable def c966tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cd3f34ccdf3343cdf3c00c100c3c3033c30c1
noncomputable def c966tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcc3ef0cf03fccc8f3230cbc320ccbf32
noncomputable def c966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c966tl c966tr
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c966t⟩
theorem c966tl_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tl.values = true := by
  decide +kernel
theorem c966tr_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tr.values = true := by
  decide +kernel
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 1) c966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c966tl c966tr (by decide +kernel) c966tl_closed c966tr_closed
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 17582595217
noncomputable def c967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3ef0cc3cd00c0cf00304332
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c967t⟩
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  decide +kernel
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 17774595217
noncomputable def c968tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cdc304ccd0f37cf000c3c3033c00c1
noncomputable def c968tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff0cf03f03fcf3230c8332ccc8c3e
noncomputable def c968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c968tl c968tr
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c968t⟩
theorem c968tl_closed : every (GhostNGram.checkLocal c968M c968S 1) c968tl.values = true := by
  decide +kernel
theorem c968tr_closed : every (GhostNGram.checkLocal c968M c968S 1) c968tr.values = true := by
  decide +kernel
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 1) c968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c968tl c968tr (by decide +kernel) c968tl_closed c968tr_closed
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 17838595217
noncomputable def c969tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcd30cb3cdf3343cd3f340c1c304cf000c3c30f3c0ccd
noncomputable def c969tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0fff0cf03ff0fcc3e33f8f320ccb332fccbcfe
noncomputable def c969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c969tl c969tr
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c969t⟩
theorem c969tl_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tl.values = true := by
  decide +kernel
theorem c969tr_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tr.values = true := by
  decide +kernel
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 1) c969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c969tl c969tr (by decide +kernel) c969tl_closed c969tr_closed
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 17902595217
noncomputable def c970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc3ef0cc0ff0f3433200c0cf00304c3e
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c970t⟩
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 1) c970t.values = true := by
  decide +kernel
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 16692995297
noncomputable def c971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf340c1c304ccdf3c00cc00c3c3033c30cc
noncomputable def c971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03fc0fc0ffccc8f323f34c320cc8c3e
noncomputable def c971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c971tl c971tr
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c971t⟩
theorem c971tl_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tl.values = true := by
  decide +kernel
theorem c971tr_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tr.values = true := by
  decide +kernel
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 1) c971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c971tl c971tr (by decide +kernel) c971tl_closed c971tr_closed
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 16692995497
noncomputable def c972tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf373cdc304ccdf3340fcc3f0cf000c3c30f3c00c1
noncomputable def c972tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff30fb03f30ff3323ccbc32ff34c320ccbf32
noncomputable def c972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c972tl c972tr
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c972t⟩
theorem c972tl_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tl.values = true := by
  decide +kernel
theorem c972tr_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tr.values = true := by
  decide +kernel
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 1) c972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c972tl c972tr (by decide +kernel) c972tl_closed c972tr_closed
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 16696195217
noncomputable def c973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf340cdc334ccdf3c00c100c3c3033c30c1
noncomputable def c973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03fc0fc0ffccc8f323f34c320cc8c3e
noncomputable def c973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c973tl c973tr
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c973t⟩
theorem c973tl_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tl.values = true := by
  decide +kernel
theorem c973tr_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tr.values = true := by
  decide +kernel
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 1) c973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c973tl c973tr (by decide +kernel) c973tl_closed c973tr_closed
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 16699395297
noncomputable def c974tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f37fcd0f34ccdf3373cd0304cccf330cf000c3c30f3c30c1
noncomputable def c974tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffc3f8c3e03fb03f3fc83f2cfc8f320ccb332fccbff2
noncomputable def c974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c974tl c974tr
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c974t⟩
theorem c974tl_closed : every (GhostNGram.checkLocal c974M c974S 1) c974tl.values = true := by
  decide +kernel
theorem c974tr_closed : every (GhostNGram.checkLocal c974M c974S 1) c974tr.values = true := by
  decide +kernel
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 1) c974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c974tl c974tr (by decide +kernel) c974tl_closed c974tr_closed
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 16699395497
noncomputable def c975tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc323f37fcd0f34ccdf3373cd0304cfcf3f0cf000c3c30f3c30c1
noncomputable def c975tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30fff0fc0ffc3f8c3e03fb03f3fc83f2cfc8f320ccb332fccbff2
noncomputable def c975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c975tl c975tr
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c975t⟩
theorem c975tl_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tl.values = true := by
  decide +kernel
theorem c975tr_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tr.values = true := by
  decide +kernel
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 1) c975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c975tl c975tr (by decide +kernel) c975tl_closed c975tr_closed
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 16702595217
noncomputable def c976t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0cc8c3e030403033c03cd
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c976t⟩
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 1) c976t.values = true := by
  decide +kernel
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 17988995217
noncomputable def c977tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f07fc1f3040c133043c1cfc0cf00fc00f000c3030c3c0ff0
noncomputable def c977tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffc0330fcf0e0cc830efc3bc3f
noncomputable def c977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c977tl c977tr
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c977t⟩
theorem c977tl_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tl.values = true := by
  decide +kernel
theorem c977tr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tr.values = true := by
  decide +kernel
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c977tl c977tr (by decide +kernel) c977tl_closed c977tr_closed
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 17992195217
noncomputable def c978tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f37fcdf3043cdcf340c1c304cf000c3030f3c0cc1
noncomputable def c978tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fff0ef00cc3f0c3b30eccc8f32fcc8f0e
noncomputable def c978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c978tl c978tr
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c978t⟩
theorem c978tl_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tl.values = true := by
  decide +kernel
theorem c978tr_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tr.values = true := by
  decide +kernel
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 1) c978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c978tl c978tr (by decide +kernel) c978tl_closed c978tr_closed
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 18008195217
noncomputable def c979tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc330f00cfc300f0000c3c030003c030f0
noncomputable def c979tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f0403c1c0f04f0c1fcfc000c1c0307f0c1
noncomputable def c979tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c979tlll c979tllr
noncomputable def c979tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0373c0d3f037cc0d030370c0d330343c0d
noncomputable def c979tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff34cfcdf3f340fcdc0f34c3cdf0f370fcd
noncomputable def c979tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c979tlrl c979tlrr
noncomputable def c979tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246721) c979tll c979tlr
noncomputable def c979trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3ccbc33203ccb03323ff37ffcd00cc8c332
noncomputable def c979trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc38330eccc38ff32f3cc83f32cfccbff32
noncomputable def c979trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c979trll c979trlr
noncomputable def c979trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0fff03ff30fff30ffc03fc30ff00ffcf03ff0c0c303fc0c0cf003fc00c030330c0c00ff
noncomputable def c979tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258830) c979trl c979trr
noncomputable def c979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212941) c979tl c979tr
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c979t⟩
theorem c979tlll_closed : every (GhostNGram.checkLocal c979M c979S 2) c979tlll.values = true := by
  decide +kernel
theorem c979tllr_closed : every (GhostNGram.checkLocal c979M c979S 2) c979tllr.values = true := by
  decide +kernel
theorem c979tll_closed : every (GhostNGram.checkLocal c979M c979S 2) c979tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c979tlll c979tllr (by decide +kernel) c979tlll_closed c979tllr_closed
theorem c979tlrl_closed : every (GhostNGram.checkLocal c979M c979S 2) c979tlrl.values = true := by
  decide +kernel
theorem c979tlrr_closed : every (GhostNGram.checkLocal c979M c979S 2) c979tlrr.values = true := by
  decide +kernel
theorem c979tlr_closed : every (GhostNGram.checkLocal c979M c979S 2) c979tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c979tlrl c979tlrr (by decide +kernel) c979tlrl_closed c979tlrr_closed
theorem c979tl_closed : every (GhostNGram.checkLocal c979M c979S 2) c979tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246721) c979tll c979tlr (by decide +kernel) c979tll_closed c979tlr_closed
theorem c979trll_closed : every (GhostNGram.checkLocal c979M c979S 2) c979trll.values = true := by
  decide +kernel
theorem c979trlr_closed : every (GhostNGram.checkLocal c979M c979S 2) c979trlr.values = true := by
  decide +kernel
theorem c979trl_closed : every (GhostNGram.checkLocal c979M c979S 2) c979trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c979trll c979trlr (by decide +kernel) c979trll_closed c979trlr_closed
theorem c979trr_closed : every (GhostNGram.checkLocal c979M c979S 2) c979trr.values = true := by
  decide +kernel
theorem c979tr_closed : every (GhostNGram.checkLocal c979M c979S 2) c979tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258830) c979trl c979trr (by decide +kernel) c979trl_closed c979trr_closed
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 2) c979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212941) c979tl c979tr (by decide +kernel) c979tl_closed c979tr_closed
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 18020995217
noncomputable def c980tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f37fcdf3043cdcf340c1c304cf000c3030f3c0cc1
noncomputable def c980tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fff3ef00cc3f0cfb33eccc8f32fcc8f3e
noncomputable def c980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c980tl c980tr
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c980t⟩
theorem c980tl_closed : every (GhostNGram.checkLocal c980M c980S 1) c980tl.values = true := by
  decide +kernel
theorem c980tr_closed : every (GhostNGram.checkLocal c980M c980S 1) c980tr.values = true := by
  decide +kernel
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 1) c980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c980tl c980tr (by decide +kernel) c980tl_closed c980tr_closed
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 18024195217
noncomputable def c981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fc0fffcf833e3cfbc030f34cc1f304cf000c30300304332
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c981t⟩
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 1) c981t.values = true := by
  decide +kernel
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 18113795217
noncomputable def c982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cd3f340cdc3343cdf3c00c100c0c3033c30c1
noncomputable def c982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ffc0300fcc3f3ccbf32c0c8332ccc8c03
noncomputable def c982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c982tl c982tr
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c982t⟩
theorem c982tl_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tl.values = true := by
  decide +kernel
theorem c982tr_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tr.values = true := by
  decide +kernel
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 1) c982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c982tl c982tr (by decide +kernel) c982tl_closed c982tr_closed
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 18305795277
noncomputable def c983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3343cd03070c1033400cc030cf000c0c30f3c0c0c
noncomputable def c983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0fff00c03f30ff3323ccb0323f340320cc8c03
noncomputable def c983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c983tl c983tr
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c983t⟩
theorem c983tl_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tl.values = true := by
  decide +kernel
theorem c983tr_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tr.values = true := by
  decide +kernel
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 1) c983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c983tl c983tr (by decide +kernel) c983tl_closed c983tr_closed
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 18305795297
noncomputable def c984t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc03f30fcc03000f003f00c3cd03040cd003003030c0cf03030332
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c984t⟩
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 1) c984t.values = true := by
  decide +kernel
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 18305795337
noncomputable def c985t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc332f00cc3f30300c100c0cf000303cd
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c985t⟩
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  decide +kernel
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 18305795357
noncomputable def c986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f03fc332000fc03030400d00c0cf030303cd
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c986t⟩
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 1) c986t.values = true := by
  decide +kernel
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 18305795397
noncomputable def c987t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f03ffc03000cc0300fc0c10f3400c00c0cf03030332
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c987t⟩
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 1) c987t.values = true := by
  decide +kernel
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 18305795477
noncomputable def c988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf373cd33340c1c307ccd30f003cc0f0cf000c3c30f3c3c3c
noncomputable def c988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ff03f300fc0330ff3323ccbc32ff34c320ccbf32
noncomputable def c988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c988tl c988tr
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c988t⟩
theorem c988tl_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tl.values = true := by
  decide +kernel
theorem c988tr_closed : every (GhostNGram.checkLocal c988M c988S 1) c988tr.values = true := by
  decide +kernel
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 1) c988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c988tl c988tr (by decide +kernel) c988tl_closed c988tr_closed
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 18305795537
noncomputable def c989tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff3ffc33f3cfc0ff0c3cf0f03f000c0cf03fc00fc
noncomputable def c989tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fc3320f043cdf00c0ff
noncomputable def c989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c989tl c989tr
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c989t⟩
theorem c989tl_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tl.values = true := by
  decide +kernel
theorem c989tr_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tr.values = true := by
  decide +kernel
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 1) c989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c989tl c989tr (by decide +kernel) c989tl_closed c989tr_closed
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 18305795557
noncomputable def c990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f03ffc030cc8c0300fc0c1033403c00c0cf030f03cd
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c990t⟩
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  decide +kernel
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 18305795597
noncomputable def c991t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0ccbc0330fc0c100c0cf030f03cd
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c991t⟩
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  decide +kernel
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 18379395217
noncomputable def c992tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3400d30340cd0004c0100c0c3033c00c1
noncomputable def c992tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff00c03f30ff0030cc800e000cc03
noncomputable def c992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c992tl c992tr
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c992t⟩
theorem c992tl_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tl.values = true := by
  decide +kernel
theorem c992tr_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tr.values = true := by
  decide +kernel
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c992tl c992tr (by decide +kernel) c992tl_closed c992tr_closed
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 18388995217
noncomputable def c993t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fc0ff003b003f00cc0d0f34c0100c0cf00304332
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c993t⟩
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 1) c993t.values = true := by
  decide +kernel
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 18411395217
noncomputable def c994tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc100070013004cf000c0c30f0c3cf0
noncomputable def c994tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf34ccd0f340cd003700d30370cd
noncomputable def c994tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c994tll c994tlr
noncomputable def c994trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f8f3200f833200cb03230cb332
noncomputable def c994trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03fc03fc00cc03f00f03f
noncomputable def c994tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c994trl c994trr
noncomputable def c994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c994tl c994tr
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c994t⟩
theorem c994tll_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tll.values = true := by
  decide +kernel
theorem c994tlr_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tlr.values = true := by
  decide +kernel
theorem c994tl_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c994tll c994tlr (by decide +kernel) c994tll_closed c994tlr_closed
theorem c994trl_closed : every (GhostNGram.checkLocal c994M c994S 1) c994trl.values = true := by
  decide +kernel
theorem c994trr_closed : every (GhostNGram.checkLocal c994M c994S 1) c994trr.values = true := by
  decide +kernel
theorem c994tr_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c994trl c994trr (by decide +kernel) c994trl_closed c994trr_closed
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c994tl c994tr (by decide +kernel) c994tl_closed c994tr_closed
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 18443395217
noncomputable def c995tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f34032c3343cdcf340c1c304cf000c0c30f3c00cd
noncomputable def c995tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0fff00c03f30ff00e3038f320ccb3320038c03
noncomputable def c995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c995tl c995tr
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c995t⟩
theorem c995tl_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tl.values = true := by
  decide +kernel
theorem c995tr_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tr.values = true := by
  decide +kernel
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c995tl c995tr (by decide +kernel) c995tl_closed c995tr_closed
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part135
