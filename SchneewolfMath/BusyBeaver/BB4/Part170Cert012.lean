import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c824M : Machine 4 := unpackMachine4 462613277
noncomputable def c824tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333030cc3c3300ccc00330000c33030fc0c30330
noncomputable def c824tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0c33030c30c33f00cfccc0300ccc030030c
noncomputable def c824tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62256) c824tlll c824tllr
noncomputable def c824tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3310ccc733313ccc43031ccc30f30cfcc333031
noncomputable def c824tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c43cf1cf3c4ccf1c03c40cf1c33c7ccf1
noncomputable def c824tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c824tlrl c824tlrr
noncomputable def c824tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c824tll c824tlr
noncomputable def c824trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccdc3334cccdf3337f0cd30337c0cd3c3340ccd
noncomputable def c824trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c800f2c03cbc0323f337fccd300c8f032
noncomputable def c824trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212173) c824trll c824trlr
noncomputable def c824trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300ef33c8fcf2ff3cb0cf23c3cbf0f2033c8ccf2
noncomputable def c824trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf330fc0c33330cc003ccc38f30efcc38c0c3
noncomputable def c824trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c824trrl c824trrr
noncomputable def c824tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c824trl c824trr
noncomputable def c824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c824tl c824tr
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c824t⟩
theorem c824tlll_closed : every (GhostNGram.checkLocal c824M c824S 2) c824tlll.values = true := by
  decide +kernel
theorem c824tllr_closed : every (GhostNGram.checkLocal c824M c824S 2) c824tllr.values = true := by
  decide +kernel
theorem c824tll_closed : every (GhostNGram.checkLocal c824M c824S 2) c824tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62256) c824tlll c824tllr (by decide +kernel) c824tlll_closed c824tllr_closed
theorem c824tlrl_closed : every (GhostNGram.checkLocal c824M c824S 2) c824tlrl.values = true := by
  decide +kernel
theorem c824tlrr_closed : every (GhostNGram.checkLocal c824M c824S 2) c824tlrr.values = true := by
  decide +kernel
theorem c824tlr_closed : every (GhostNGram.checkLocal c824M c824S 2) c824tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c824tlrl c824tlrr (by decide +kernel) c824tlrl_closed c824tlrr_closed
theorem c824tl_closed : every (GhostNGram.checkLocal c824M c824S 2) c824tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c824tll c824tlr (by decide +kernel) c824tll_closed c824tlr_closed
theorem c824trll_closed : every (GhostNGram.checkLocal c824M c824S 2) c824trll.values = true := by
  decide +kernel
theorem c824trlr_closed : every (GhostNGram.checkLocal c824M c824S 2) c824trlr.values = true := by
  decide +kernel
theorem c824trl_closed : every (GhostNGram.checkLocal c824M c824S 2) c824trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212173) c824trll c824trlr (by decide +kernel) c824trll_closed c824trlr_closed
theorem c824trrl_closed : every (GhostNGram.checkLocal c824M c824S 2) c824trrl.values = true := by
  decide +kernel
theorem c824trrr_closed : every (GhostNGram.checkLocal c824M c824S 2) c824trrr.values = true := by
  decide +kernel
theorem c824trr_closed : every (GhostNGram.checkLocal c824M c824S 2) c824trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c824trrl c824trrr (by decide +kernel) c824trrl_closed c824trrr_closed
theorem c824tr_closed : every (GhostNGram.checkLocal c824M c824S 2) c824tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c824trl c824trr (by decide +kernel) c824trl_closed c824trr_closed
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 2) c824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c824tl c824tr (by decide +kernel) c824tl_closed c824tr_closed
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 462613297
noncomputable def c825tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc4c31f0c43310c30f0c00c3c30f033f0c
noncomputable def c825tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30cc0ec00c0c3f0c8cf203c4ccdf337cf2
noncomputable def c825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c825tl c825tr
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c825t⟩
theorem c825tl_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tl.values = true := by
  decide +kernel
theorem c825tr_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tr.values = true := by
  decide +kernel
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 1) c825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c825tl c825tr (by decide +kernel) c825tl_closed c825tr_closed
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 462613337
noncomputable def c826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc4c31f0c7ccc3c33f0cff33c0c0030c0cf3c0030f0c3f30ffc030c
noncomputable def c826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c3cc0f0c33c3bff2303b003fccbfcdf0cbccd03c4ccd3f37cf2
noncomputable def c826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c826tl c826tr
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c826t⟩
theorem c826tl_closed : every (GhostNGram.checkLocal c826M c826S 1) c826tl.values = true := by
  decide +kernel
theorem c826tr_closed : every (GhostNGram.checkLocal c826M c826S 1) c826tr.values = true := by
  decide +kernel
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 1) c826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c826tl c826tr (by decide +kernel) c826tl_closed c826tr_closed
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 462613357
noncomputable def c827tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c30c0cf03030cf3c3ff000c3c30fcc000c
noncomputable def c827tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd3cc7f3103c4c31f333fcc00c7c31
noncomputable def c827tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c827tll c827tlr
noncomputable def c827trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323f37fcd30c8ccdf034f0dfc37ccd
noncomputable def c827trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3c00f303c30cc0efccbcf2ffc8f0e
noncomputable def c827tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c827trl c827trr
noncomputable def c827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c827tl c827tr
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c827t⟩
theorem c827tll_closed : every (GhostNGram.checkLocal c827M c827S 1) c827tll.values = true := by
  decide +kernel
theorem c827tlr_closed : every (GhostNGram.checkLocal c827M c827S 1) c827tlr.values = true := by
  decide +kernel
theorem c827tl_closed : every (GhostNGram.checkLocal c827M c827S 1) c827tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c827tll c827tlr (by decide +kernel) c827tll_closed c827tlr_closed
theorem c827trl_closed : every (GhostNGram.checkLocal c827M c827S 1) c827trl.values = true := by
  decide +kernel
theorem c827trr_closed : every (GhostNGram.checkLocal c827M c827S 1) c827trr.values = true := by
  decide +kernel
theorem c827tr_closed : every (GhostNGram.checkLocal c827M c827S 1) c827tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c827trl c827trr (by decide +kernel) c827trl_closed c827trr_closed
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 1) c827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c827tl c827tr (by decide +kernel) c827tl_closed c827tr_closed
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 462613377
noncomputable def c828tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cf0ffc3c0c0cc0f3000c0c30f0c3f30
noncomputable def c828tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x334f31fcc40f100c4c31fc33cccff33c31
noncomputable def c828tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c828tll c828tlr
noncomputable def c828trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc8f32fccbcf200c8c32f334fcdff37c32
noncomputable def c828trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0c303cc0f0c3fc38003303bc0e3c3b003
noncomputable def c828tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c828trl c828trr
noncomputable def c828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c828tl c828tr
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c828t⟩
theorem c828tll_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tll.values = true := by
  decide +kernel
theorem c828tlr_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tlr.values = true := by
  decide +kernel
theorem c828tl_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c828tll c828tlr (by decide +kernel) c828tll_closed c828tlr_closed
theorem c828trl_closed : every (GhostNGram.checkLocal c828M c828S 1) c828trl.values = true := by
  decide +kernel
theorem c828trr_closed : every (GhostNGram.checkLocal c828M c828S 1) c828trr.values = true := by
  decide +kernel
theorem c828tr_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c828trl c828trr (by decide +kernel) c828trl_closed c828trr_closed
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 1) c828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c828tl c828tr (by decide +kernel) c828tl_closed c828tr_closed
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 462613437
noncomputable def c829tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3cf03fc3f3000c3c300cc0cf0
noncomputable def c829tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc4c31f0c7cfc0cf0f3cfcf3ffc
noncomputable def c829tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c829tll c829tlr
noncomputable def c829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf0f303c30cf0effc8c0ec00ff32ff37c320f340f13337ccd3f37cf2
noncomputable def c829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c829tl c829tr
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c829t⟩
theorem c829tll_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tll.values = true := by
  decide +kernel
theorem c829tlr_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tlr.values = true := by
  decide +kernel
theorem c829tl_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c829tll c829tlr (by decide +kernel) c829tll_closed c829tlr_closed
theorem c829tr_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tr.values = true := by
  decide +kernel
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 1) c829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c829tl c829tr (by decide +kernel) c829tl_closed c829tr_closed
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 462613457
noncomputable def c830t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00cc0ef03bccdf3c4ccdf0c80f130c7c313cf0030f0c033cfcf0cf1
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c830t⟩
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  decide +kernel
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 462613477
noncomputable def c831t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00fcf2303bc323337ccd33cbc31fcf0c310cf0030f0c3c3c3cf00f1
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c831t⟩
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 1) c831t.values = true := by
  decide +kernel
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 462613497
noncomputable def c832tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff0fc3c3fcf0fcfc3f330000c3f030ff0c3ff30
noncomputable def c832tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cd03034330d0fc343c310ccf03f3c0c0c400f1
noncomputable def c832tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3132) c832tll c832tlr
noncomputable def c832trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0033fcc8300e0f038fc323cf34ffcd3c0c8f332
noncomputable def c832trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff0cfcc33cf0c3f0330c0c330333c0cf0c3
noncomputable def c832tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52227) c832trl c832trr
noncomputable def c832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c832tl c832tr
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c832t⟩
theorem c832tll_closed : every (GhostNGram.checkLocal c832M c832S 2) c832tll.values = true := by
  decide +kernel
theorem c832tlr_closed : every (GhostNGram.checkLocal c832M c832S 2) c832tlr.values = true := by
  decide +kernel
theorem c832tl_closed : every (GhostNGram.checkLocal c832M c832S 2) c832tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3132) c832tll c832tlr (by decide +kernel) c832tll_closed c832tlr_closed
theorem c832trl_closed : every (GhostNGram.checkLocal c832M c832S 2) c832trl.values = true := by
  decide +kernel
theorem c832trr_closed : every (GhostNGram.checkLocal c832M c832S 2) c832trr.values = true := by
  decide +kernel
theorem c832tr_closed : every (GhostNGram.checkLocal c832M c832S 2) c832tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52227) c832trl c832trr (by decide +kernel) c832trl_closed c832trr_closed
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 2) c832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c832tl c832tr (by decide +kernel) c832tl_closed c832tr_closed
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 462613557
noncomputable def c833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc7c313cc7ffcfcf3cfc30c433cffc3c3cfcc0030f0c0330f3c0f3c
noncomputable def c833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c3cc0f0c33c3bff2303b003fccbfcdf0cbccd0334ccd3f37cf2
noncomputable def c833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c833tl c833tr
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c833t⟩
theorem c833tl_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tl.values = true := by
  decide +kernel
theorem c833tr_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tr.values = true := by
  decide +kernel
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c833tl c833tr (by decide +kernel) c833tl_closed c833tr_closed
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 462621217
noncomputable def c834tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3c0fcf03fcc3ff303c3c3fc303ccc3f030000c0f0303f0c3f330
noncomputable def c834tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0d00c340c310f0c400f1fffc000313cfc3f3f03ffc03031
noncomputable def c834tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c834tll c834tlr
noncomputable def c834trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c8f0323cf343fcd3ff343ccd3f33430cd03c343f0d3c33433cd
noncomputable def c834trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc30333c0c3c0e3000ccc030fcc8ff323f0c833323ccc8300e
noncomputable def c834tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c834trl c834trr
noncomputable def c834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c834tl c834tr
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c834t⟩
theorem c834tll_closed : every (GhostNGram.checkLocal c834M c834S 2) c834tll.values = true := by
  decide +kernel
theorem c834tlr_closed : every (GhostNGram.checkLocal c834M c834S 2) c834tlr.values = true := by
  decide +kernel
theorem c834tl_closed : every (GhostNGram.checkLocal c834M c834S 2) c834tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c834tll c834tlr (by decide +kernel) c834tll_closed c834tlr_closed
theorem c834trl_closed : every (GhostNGram.checkLocal c834M c834S 2) c834trl.values = true := by
  decide +kernel
theorem c834trr_closed : every (GhostNGram.checkLocal c834M c834S 2) c834trr.values = true := by
  decide +kernel
theorem c834tr_closed : every (GhostNGram.checkLocal c834M c834S 2) c834tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c834trl c834trr (by decide +kernel) c834trl_closed c834trr_closed
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 2) c834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c834tl c834tr (by decide +kernel) c834tl_closed c834tr_closed
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 462629237
noncomputable def c835tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c7cf13cc7f3103c4c31f0c7c3000c3030f030331
noncomputable def c835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f0c33c3bf0ec00cc0ef038cf2f337c32f3c830e
noncomputable def c835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c835tl c835tr
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c835t⟩
theorem c835tl_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tl.values = true := by
  decide +kernel
theorem c835tr_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tr.values = true := by
  decide +kernel
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c835tl c835tr (by decide +kernel) c835tl_closed c835tr_closed
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 462629257
noncomputable def c836tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f13337f31ccc4f3103c4c31f0c7c0c00c3c30c0c4331
noncomputable def c836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f0c33c3bf0ec00cc0e0c38cf230cbc32f3cb30e
noncomputable def c836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c836tl c836tr
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c836t⟩
theorem c836tl_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tl.values = true := by
  decide +kernel
theorem c836tr_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tr.values = true := by
  decide +kernel
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 1) c836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c836tl c836tr (by decide +kernel) c836tl_closed c836tr_closed
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 462629277
noncomputable def c837tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33331f0cc43331cc0c7c0310c0c40331fc033f0f03c030f030000c33030fc0c3f0cc
noncomputable def c837tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcf37c032fc33730cd3c334f3cdf0337ff31003c73f31fccc43f313fcc430cd
noncomputable def c837tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c837tll c837tlr
noncomputable def c837trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0c38330e0c03bf3f2f0038030efc3cb30f23c3cbf3323c0c8f3320c3c8f3f2
noncomputable def c837trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f0fc3c33030c00c3c030fc0c3c000cff0effc383f0e3cc3bf30ecfc38c003
noncomputable def c837tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c837trl c837trr
noncomputable def c837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c837tl c837tr
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c837t⟩
theorem c837tll_closed : every (GhostNGram.checkLocal c837M c837S 2) c837tll.values = true := by
  decide +kernel
theorem c837tlr_closed : every (GhostNGram.checkLocal c837M c837S 2) c837tlr.values = true := by
  decide +kernel
theorem c837tl_closed : every (GhostNGram.checkLocal c837M c837S 2) c837tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c837tll c837tlr (by decide +kernel) c837tll_closed c837tlr_closed
theorem c837trl_closed : every (GhostNGram.checkLocal c837M c837S 2) c837trl.values = true := by
  decide +kernel
theorem c837trr_closed : every (GhostNGram.checkLocal c837M c837S 2) c837trr.values = true := by
  decide +kernel
theorem c837tr_closed : every (GhostNGram.checkLocal c837M c837S 2) c837tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c837trl c837trr (by decide +kernel) c837trl_closed c837trr_closed
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 2) c837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c837tl c837tr (by decide +kernel) c837tl_closed c837tr_closed
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 462629297
noncomputable def c838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334f31fcc40f130c7c3100c3c30f030331
noncomputable def c838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30ff0ec00c0c3303830ef0c8cf2f3c8f0e
noncomputable def c838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c838tl c838tr
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c838t⟩
theorem c838tl_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tl.values = true := by
  decide +kernel
theorem c838tr_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tr.values = true := by
  decide +kernel
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c838tl c838tr (by decide +kernel) c838tl_closed c838tr_closed
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 462629337
noncomputable def c839tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3103c7c310cc4f313033c0c00c3c300030c31
noncomputable def c839tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3c30cf0efc3b003f3c8c0ef337c3233c830e
noncomputable def c839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c839tl c839tr
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c839t⟩
theorem c839tl_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tl.values = true := by
  decide +kernel
theorem c839tr_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tr.values = true := by
  decide +kernel
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 1) c839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c839tl c839tr (by decide +kernel) c839tl_closed c839tr_closed
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 462629457
noncomputable def c840tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334f31fcc40f130c7c3100c3c30f0f0331
noncomputable def c840tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30ff0ec00c0c3303830ef0c8cf2f3c8f0e
noncomputable def c840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c840tl c840tr
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c840t⟩
theorem c840tl_closed : every (GhostNGram.checkLocal c840M c840S 1) c840tl.values = true := by
  decide +kernel
theorem c840tr_closed : every (GhostNGram.checkLocal c840M c840S 1) c840tr.values = true := by
  decide +kernel
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 1) c840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c840tl c840tr (by decide +kernel) c840tl_closed c840tr_closed
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 462629477
noncomputable def c841tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334f31fcc40f130c7c3100c3c30f0f0331
noncomputable def c841tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30ff0ec00c0c3303830ef0c8cf2f3c8f0e
noncomputable def c841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c841tl c841tr
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c841t⟩
theorem c841tl_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tl.values = true := by
  decide +kernel
theorem c841tr_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tr.values = true := by
  decide +kernel
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 1) c841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c841tl c841tr (by decide +kernel) c841tl_closed c841tr_closed
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 462629497
noncomputable def c842tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccd3037f3103c7c0d0cc4c31f0c7c3c00c3c3000c4f31
noncomputable def c842tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f0c3c00ff0e000fc030c38c0ef03bcf2f0c8cf20038f0e
noncomputable def c842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c842tl c842tr
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c842t⟩
theorem c842tl_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tl.values = true := by
  decide +kernel
theorem c842tr_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tr.values = true := by
  decide +kernel
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 1) c842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c842tl c842tr (by decide +kernel) c842tl_closed c842tr_closed
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 1742637217
noncomputable def c843tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff1c3c43f1cfc4c31f0c40f000c3c30c3c00f1
noncomputable def c843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3f00f0c3f30f333bccef337c32303b003
noncomputable def c843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c843tl c843tr
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c843t⟩
theorem c843tl_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tl.values = true := by
  decide +kernel
theorem c843tr_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tr.values = true := by
  decide +kernel
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 1) c843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c843tl c843tr (by decide +kernel) c843tl_closed c843tr_closed
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 3022637217
noncomputable def c844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0fc00fc32303830f33340f1c3c4c3100c3c30f0c7ccd
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c844t⟩
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 1) c844t.values = true := by
  decide +kernel
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 9422637217
noncomputable def c845tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3c0fcf03fcc3ff303c3c3fc303ccc3f030000c0f0303f0c3f330
noncomputable def c845tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc334f0cd0f0c400f10303400310c0c4fff03cfc3f3f0fffc00c31
noncomputable def c845tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c845tll c845tlr
noncomputable def c845trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccc83f320f0c8fc320ccc8ffcd0c0c8f3cd3f33433cd0ff34f032
noncomputable def c845trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f0fc3ccf0300c3c330f3000ccc030c0383c0e0000cc303
noncomputable def c845tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65330) c845trl c845trr
noncomputable def c845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c845tl c845tr
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c845t⟩
theorem c845tll_closed : every (GhostNGram.checkLocal c845M c845S 2) c845tll.values = true := by
  decide +kernel
theorem c845tlr_closed : every (GhostNGram.checkLocal c845M c845S 2) c845tlr.values = true := by
  decide +kernel
theorem c845tl_closed : every (GhostNGram.checkLocal c845M c845S 2) c845tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c845tll c845tlr (by decide +kernel) c845tll_closed c845tlr_closed
theorem c845trl_closed : every (GhostNGram.checkLocal c845M c845S 2) c845trl.values = true := by
  decide +kernel
theorem c845trr_closed : every (GhostNGram.checkLocal c845M c845S 2) c845trr.values = true := by
  decide +kernel
theorem c845tr_closed : every (GhostNGram.checkLocal c845M c845S 2) c845tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65330) c845trl c845trr (by decide +kernel) c845trl_closed c845trr_closed
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 2) c845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c845tl c845tr (by decide +kernel) c845tl_closed c845tr_closed
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 10702637217
noncomputable def c846tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cd033340c313ffc03031003c4f0f03f3c03330000c3f0300fcc0f3f0
noncomputable def c846tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c0f0f3000c030303c0c3f320c0380c320ff34f0320ccc80c0e
noncomputable def c846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c846tl c846tr
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c846t⟩
theorem c846tl_closed : every (GhostNGram.checkLocal c846M c846S 2) c846tl.values = true := by
  decide +kernel
theorem c846tr_closed : every (GhostNGram.checkLocal c846M c846S 2) c846tr.values = true := by
  decide +kernel
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 2) c846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c846tl c846tr (by decide +kernel) c846tl_closed c846tr_closed
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 11982637217
noncomputable def c847tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c3f3303fcc3ff303f0c3fc30000c0f030fc0c0f330
noncomputable def c847tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccd003c430cd3c3343031fcfc3fff0000c43c31
noncomputable def c847tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c847tll c847tlr
noncomputable def c847trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf038f3323fcc8300e3c0c83c323cf34ffcd0c0c8fc32
noncomputable def c847trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f0303c030f0cc3cc3033000c0c033300ccf03
noncomputable def c847tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c847trl c847trr
noncomputable def c847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c847tl c847tr
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c847t⟩
theorem c847tll_closed : every (GhostNGram.checkLocal c847M c847S 2) c847tll.values = true := by
  decide +kernel
theorem c847tlr_closed : every (GhostNGram.checkLocal c847M c847S 2) c847tlr.values = true := by
  decide +kernel
theorem c847tl_closed : every (GhostNGram.checkLocal c847M c847S 2) c847tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c847tll c847tlr (by decide +kernel) c847tll_closed c847tlr_closed
theorem c847trl_closed : every (GhostNGram.checkLocal c847M c847S 2) c847trl.values = true := by
  decide +kernel
theorem c847trr_closed : every (GhostNGram.checkLocal c847M c847S 2) c847trr.values = true := by
  decide +kernel
theorem c847tr_closed : every (GhostNGram.checkLocal c847M c847S 2) c847tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c847trl c847trr (by decide +kernel) c847trl_closed c847trr_closed
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 2) c847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c847tl c847tr (by decide +kernel) c847tl_closed c847tr_closed
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 14542637217
noncomputable def c848tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4fff00c0c40c310cfc0f3f0000c3f0303c3c03ff0
noncomputable def c848tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfcc00303c0c333f3c0c83f320cf340fcd0ff34300e
noncomputable def c848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c848tl c848tr
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c848t⟩
theorem c848tl_closed : every (GhostNGram.checkLocal c848M c848S 2) c848tl.values = true := by
  decide +kernel
theorem c848tr_closed : every (GhostNGram.checkLocal c848M c848S 2) c848tr.values = true := by
  decide +kernel
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 2) c848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c848tl c848tr (by decide +kernel) c848tl_closed c848tr_closed
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 15822637217
noncomputable def c849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffc0ef0c8c0ec00cccd33c7cf1f0c4030f0c0c3103c7ccd
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c849t⟩
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 1) c849t.values = true := by
  decide +kernel
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 18382637217
noncomputable def c850tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3f0fffc3f0f03fcc3ff30ff3c3fc303ccc3f030000c0f0303f0c3f330
noncomputable def c850tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f334f3cd0c334f0cd0f334030d0cc3400f10c0c43c31030343f0d
noncomputable def c850tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c850tll c850tlr
noncomputable def c850trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc0330c0cc0030f03800030300cf3323fcc83c320c0c8f0323f0c8300e
noncomputable def c850trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfc3f3f3ff0c0c3f00cfc3cc33f30c30c333c0c3f033c30cf3c3
noncomputable def c850tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13059) c850trl c850trr
noncomputable def c850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c850tl c850tr
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c850t⟩
theorem c850tll_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tll.values = true := by
  decide +kernel
theorem c850tlr_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tlr.values = true := by
  decide +kernel
theorem c850tl_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c850tll c850tlr (by decide +kernel) c850tll_closed c850tlr_closed
theorem c850trl_closed : every (GhostNGram.checkLocal c850M c850S 2) c850trl.values = true := by
  decide +kernel
theorem c850trr_closed : every (GhostNGram.checkLocal c850M c850S 2) c850trr.values = true := by
  decide +kernel
theorem c850tr_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13059) c850trl c850trr (by decide +kernel) c850trl_closed c850trr_closed
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 2) c850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c850tl c850tr (by decide +kernel) c850tl_closed c850tr_closed
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 462693237
noncomputable def c851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc0f333cc3f300cc00c3c3000330cc
noncomputable def c851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fc323038cfdf0c40f1c3c7cfd
noncomputable def c851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c851tl c851tr
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c851t⟩
theorem c851tl_closed : every (GhostNGram.checkLocal c851M c851S 1) c851tl.values = true := by
  decide +kernel
theorem c851tr_closed : every (GhostNGram.checkLocal c851M c851S 1) c851tr.values = true := by
  decide +kernel
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 1) c851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c851tl c851tr (by decide +kernel) c851tl_closed c851tr_closed
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 462693337
noncomputable def c852tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3033ff00033f3000c3c300cc3cf0
noncomputable def c852tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4fccff33ccc0c30f0cfc303cc
noncomputable def c852tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c852tll c852tlr
noncomputable def c852trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8ffdfff4cfd3cc7f3103c7cfd
noncomputable def c852trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0f303c30cf0ef3cbff2303b003
noncomputable def c852tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c852trl c852trr
noncomputable def c852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c852tl c852tr
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c852t⟩
theorem c852tll_closed : every (GhostNGram.checkLocal c852M c852S 1) c852tll.values = true := by
  decide +kernel
theorem c852tlr_closed : every (GhostNGram.checkLocal c852M c852S 1) c852tlr.values = true := by
  decide +kernel
theorem c852tl_closed : every (GhostNGram.checkLocal c852M c852S 1) c852tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c852tll c852tlr (by decide +kernel) c852tll_closed c852tlr_closed
theorem c852trl_closed : every (GhostNGram.checkLocal c852M c852S 1) c852trl.values = true := by
  decide +kernel
theorem c852trr_closed : every (GhostNGram.checkLocal c852M c852S 1) c852trr.values = true := by
  decide +kernel
theorem c852tr_closed : every (GhostNGram.checkLocal c852M c852S 1) c852tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c852trl c852trr (by decide +kernel) c852trl_closed c852trr_closed
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 1) c852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c852tl c852tr (by decide +kernel) c852tl_closed c852tr_closed
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 462693377
noncomputable def c853tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf031fc0c4f3ccfcf3030313c333f0cc000c3f030fc03033cc
noncomputable def c853tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c800f13c3f7f0fd0fcc4ff313ccc7f33103cc7ff31
noncomputable def c853tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c853tll c853tlr
noncomputable def c853trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30efcc38f00efc038330e3cfcbf3f23c3cbf0f20cfc8300e
noncomputable def c853trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f0fc0c300f0cc3c33000fc0030fc38ff0effc38c0c3
noncomputable def c853tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3854) c853trl c853trr
noncomputable def c853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c853tl c853tr
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c853t⟩
theorem c853tll_closed : every (GhostNGram.checkLocal c853M c853S 2) c853tll.values = true := by
  decide +kernel
theorem c853tlr_closed : every (GhostNGram.checkLocal c853M c853S 2) c853tlr.values = true := by
  decide +kernel
theorem c853tl_closed : every (GhostNGram.checkLocal c853M c853S 2) c853tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c853tll c853tlr (by decide +kernel) c853tll_closed c853tlr_closed
theorem c853trl_closed : every (GhostNGram.checkLocal c853M c853S 2) c853trl.values = true := by
  decide +kernel
theorem c853trr_closed : every (GhostNGram.checkLocal c853M c853S 2) c853trr.values = true := by
  decide +kernel
theorem c853tr_closed : every (GhostNGram.checkLocal c853M c853S 2) c853tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3854) c853trl c853trr (by decide +kernel) c853trl_closed c853trr_closed
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 2) c853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c853tl c853tr (by decide +kernel) c853tl_closed c853tr_closed
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 462693437
noncomputable def c854t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00fc323038cfdf0c40f1f3f7ffc0ff0ffc33f0030f0c3c3cf3f0c31
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c854t⟩
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 1) c854t.values = true := by
  decide +kernel
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 462693457
noncomputable def c855t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ec00fcfd03c4cfdf0cbffc30c43fc00c3c303ff3c31
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c855t⟩
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 1) c855t.values = true := by
  decide +kernel
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 3022701217
noncomputable def c856tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfd03f4cfdffc73f13fc403dc3c7c3103c403100c3c3030c43f1
noncomputable def c856tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc00cfceff3b00f333bc32303bffdcff4ffd30cbcce
noncomputable def c856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c856tl c856tr
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c856t⟩
theorem c856tl_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tl.values = true := by
  decide +kernel
theorem c856tr_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tr.values = true := by
  decide +kernel
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 1) c856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c856tl c856tr (by decide +kernel) c856tl_closed c856tr_closed
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 4302701217
noncomputable def c857tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7c3103c70f100c703100c0c30f0c0c31
noncomputable def c857tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdf3f43fdcff70fd3fc7ff103f4cfd
noncomputable def c857tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c857tll c857tlr
noncomputable def c857trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ce0338ccef33800e00c8c32f0c8c0e
noncomputable def c857trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3c00fff38003c00f00f
noncomputable def c857tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c857trl c857trr
noncomputable def c857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c857tl c857tr
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c857t⟩
theorem c857tll_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tll.values = true := by
  decide +kernel
theorem c857tlr_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tlr.values = true := by
  decide +kernel
theorem c857tl_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c857tll c857tlr (by decide +kernel) c857tll_closed c857tlr_closed
theorem c857trl_closed : every (GhostNGram.checkLocal c857M c857S 1) c857trl.values = true := by
  decide +kernel
theorem c857trr_closed : every (GhostNGram.checkLocal c857M c857S 1) c857trr.values = true := by
  decide +kernel
theorem c857tr_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c857trl c857trr (by decide +kernel) c857trl_closed c857trr_closed
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 1) c857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c857tl c857tr (by decide +kernel) c857tl_closed c857tr_closed
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 5582701217
noncomputable def c858tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcff7cfd0ff7ff1cfc4ff133f70f1f0c40f1c0c4030f0c003130c43f1
noncomputable def c858tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f0cf0f3f00fc00c00f033ffcef338fce303bffd30cbc323338003
noncomputable def c858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c858tl c858tr
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c858t⟩
theorem c858tl_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tl.values = true := by
  decide +kernel
theorem c858tr_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tr.values = true := by
  decide +kernel
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 1) c858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c858tl c858tr (by decide +kernel) c858tl_closed c858tr_closed
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 8142701217
noncomputable def c859tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3c3f3f00fcc3ff30fc3c3fc300ccc3f030000c030300f0c3f330
noncomputable def c859tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fd3cff4f0fd033f4fcfd00fc40ff10c0c43c31003c400fd
noncomputable def c859tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c859tll c859tlr
noncomputable def c859trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf383fce0f03830ce0f338f3323fcc8f0320fff4fffd3f0c8300e
noncomputable def c859trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cf33f3ccf0f3033ccccf3003ccc0f3300cc30333c0cc30f
noncomputable def c859tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49155) c859trl c859trr
noncomputable def c859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c859tl c859tr
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c859t⟩
theorem c859tll_closed : every (GhostNGram.checkLocal c859M c859S 2) c859tll.values = true := by
  decide +kernel
theorem c859tlr_closed : every (GhostNGram.checkLocal c859M c859S 2) c859tlr.values = true := by
  decide +kernel
theorem c859tl_closed : every (GhostNGram.checkLocal c859M c859S 2) c859tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c859tll c859tlr (by decide +kernel) c859tll_closed c859tlr_closed
theorem c859trl_closed : every (GhostNGram.checkLocal c859M c859S 2) c859trl.values = true := by
  decide +kernel
theorem c859trr_closed : every (GhostNGram.checkLocal c859M c859S 2) c859trr.values = true := by
  decide +kernel
theorem c859tr_closed : every (GhostNGram.checkLocal c859M c859S 2) c859tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49155) c859trl c859trr (by decide +kernel) c859trl_closed c859trr_closed
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 2) c859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c859tl c859tr (by decide +kernel) c859tl_closed c859tr_closed
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 10702701217
noncomputable def c860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4ffd0fc4cfdf3f4c31f0c7cf000c3c30ffc00f1
noncomputable def c860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3cfcec00f00ffcc8c0e30cbc323cc8cce
noncomputable def c860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c860tl c860tr
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c860t⟩
theorem c860tl_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tl.values = true := by
  decide +kernel
theorem c860tr_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tr.values = true := by
  decide +kernel
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 1) c860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c860tl c860tr (by decide +kernel) c860tl_closed c860tr_closed
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 11982701217
noncomputable def c861tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff0fc3c3fcf0fcfc3f330000c3f030ff0c3ff30
noncomputable def c861tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffd3f3f433fd3cff40c3d0f0c400f103fc4f0fd
noncomputable def c861tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c861tll c861tlr
noncomputable def c861trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fce0c0383c0e0cf38f3323fff4f0323f0c8ff32
noncomputable def c861trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcf3033ccccf30f3ccf033300cc3030cc0c3f03
noncomputable def c861tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49155) c861trl c861trr
noncomputable def c861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c861tl c861tr
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c861t⟩
theorem c861tll_closed : every (GhostNGram.checkLocal c861M c861S 2) c861tll.values = true := by
  decide +kernel
theorem c861tlr_closed : every (GhostNGram.checkLocal c861M c861S 2) c861tlr.values = true := by
  decide +kernel
theorem c861tl_closed : every (GhostNGram.checkLocal c861M c861S 2) c861tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c861tll c861tlr (by decide +kernel) c861tll_closed c861tlr_closed
theorem c861trl_closed : every (GhostNGram.checkLocal c861M c861S 2) c861trl.values = true := by
  decide +kernel
theorem c861trr_closed : every (GhostNGram.checkLocal c861M c861S 2) c861trr.values = true := by
  decide +kernel
theorem c861tr_closed : every (GhostNGram.checkLocal c861M c861S 2) c861tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49155) c861trl c861trr (by decide +kernel) c861trl_closed c861trr_closed
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 2) c861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c861tl c861tr (by decide +kernel) c861tl_closed c861tr_closed
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 15822701217
noncomputable def c862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f4cfd30f4ff1ffc40fd0fc40f1c3c4c3100c3c30f0c73f1
noncomputable def c862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc00cfceff3b03f333bc323038ffd0ff73fdfff7cce
noncomputable def c862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c862tl c862tr
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c862t⟩
theorem c862tl_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tl.values = true := by
  decide +kernel
theorem c862tr_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tr.values = true := by
  decide +kernel
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 1) c862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c862tl c862tr (by decide +kernel) c862tl_closed c862tr_closed
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 17102701217
noncomputable def c863tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ff7ff1cfc4ff133f40f1c3c4c3100c3c30f0c43f1
noncomputable def c863tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff0033f3bfcec0fcc0e3338c323ff7ffdf0cbcce
noncomputable def c863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c863tl c863tr
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c863t⟩
theorem c863tl_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tl.values = true := by
  decide +kernel
theorem c863tr_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tr.values = true := by
  decide +kernel
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 1) c863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c863tl c863tr (by decide +kernel) c863tl_closed c863tr_closed
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 18382701217
noncomputable def c864tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc4cf1f3c43f1f0c40f100c3c3030c70f1
noncomputable def c864tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff70fd33f7cfd30f7c3dffc403dc0f40fd
noncomputable def c864tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c864tll c864tlr
noncomputable def c864trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00fcce3f3bfce303bc0e3ff7ffdf0c8cce
noncomputable def c864trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcffcffcffff0ff0fff00f03f30fccff
noncomputable def c864tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c864trl c864trr
noncomputable def c864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c864tl c864tr
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c864t⟩
theorem c864tll_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tll.values = true := by
  decide +kernel
theorem c864tlr_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tlr.values = true := by
  decide +kernel
theorem c864tl_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c864tll c864tlr (by decide +kernel) c864tll_closed c864tlr_closed
theorem c864trl_closed : every (GhostNGram.checkLocal c864M c864S 1) c864trl.values = true := by
  decide +kernel
theorem c864trr_closed : every (GhostNGram.checkLocal c864M c864S 1) c864trr.values = true := by
  decide +kernel
theorem c864tr_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c864trl c864trr (by decide +kernel) c864trl_closed c864trr_closed
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 1) c864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c864tl c864tr (by decide +kernel) c864tl_closed c864tr_closed
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 20942701217
noncomputable def c865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f133f4c31f0c40f1f3c0ff000c3c3033c3ff0
noncomputable def c865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcffcfcec00f03ff0c8c0e0ff4ffdfff4cce
noncomputable def c865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c865tl c865tr
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c865t⟩
theorem c865tl_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tl.values = true := by
  decide +kernel
theorem c865tr_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tr.values = true := by
  decide +kernel
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 1) c865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c865tl c865tr (by decide +kernel) c865tl_closed c865tr_closed
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 22222701217
noncomputable def c866tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ff7ff10fc4ff133f40f133c4c3100c3c30f0c7cf1
noncomputable def c866tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ffff3b003c0fcccef338c0efff7c32f038fce
noncomputable def c866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c866tl c866tr
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c866t⟩
theorem c866tl_closed : every (GhostNGram.checkLocal c866M c866S 1) c866tl.values = true := by
  decide +kernel
theorem c866tr_closed : every (GhostNGram.checkLocal c866M c866S 1) c866tr.values = true := by
  decide +kernel
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 1) c866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c866tl c866tr (by decide +kernel) c866tl_closed c866tr_closed
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 4302709217
noncomputable def c867tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd30c80f1c3c4cfdc0c4c3100c3c3000c7c31
noncomputable def c867tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33c003c00c0cfcf38fce0038c0e0f3bfce
noncomputable def c867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c867tl c867tr
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c867t⟩
theorem c867tl_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tl.values = true := by
  decide +kernel
theorem c867tr_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tr.values = true := by
  decide +kernel
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c867tl c867tr (by decide +kernel) c867tl_closed c867tr_closed
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 5582709217
noncomputable def c868tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd30c80f1c3c4cfdc0c4c3100c3c3000c7c31
noncomputable def c868tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33f003003c0cf3f3bfce30383cecf38003
noncomputable def c868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c868tl c868tr
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c868t⟩
theorem c868tl_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tl.values = true := by
  decide +kernel
theorem c868tr_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tr.values = true := by
  decide +kernel
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 1) c868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c868tl c868tr (by decide +kernel) c868tl_closed c868tr_closed
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 15822709217
noncomputable def c869tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8c3d33f7cfdf0c40f100c3c3030c70f1
noncomputable def c869tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff00300fc0ffcf38fce033b0ce0f3bfce
noncomputable def c869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c869tl c869tr
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c869t⟩
theorem c869tl_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tl.values = true := by
  decide +kernel
theorem c869tr_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tr.values = true := by
  decide +kernel
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c869tl c869tr (by decide +kernel) c869tl_closed c869tr_closed
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 17102709217
noncomputable def c870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70f133f7c3100c3c3030c40f1
noncomputable def c870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff00303fcfce30383cecf3bfce
noncomputable def c870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c870tl c870tr
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c870t⟩
theorem c870tl_closed : every (GhostNGram.checkLocal c870M c870S 1) c870tl.values = true := by
  decide +kernel
theorem c870tr_closed : every (GhostNGram.checkLocal c870M c870S 1) c870tr.values = true := by
  decide +kernel
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 1) c870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c870tl c870tr (by decide +kernel) c870tl_closed c870tr_closed
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 22222709217
noncomputable def c871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd0fc4ff1ffc40f133c4c3100c3c30f0c7cf1
noncomputable def c871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fffcec00f03ff3383ce303bc0e3338fce
noncomputable def c871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c871tl c871tr
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c871t⟩
theorem c871tl_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tl.values = true := by
  decide +kernel
theorem c871tr_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tr.values = true := by
  decide +kernel
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c871tl c871tr (by decide +kernel) c871tl_closed c871tr_closed
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 5582717217
noncomputable def c872tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd30c80f1c3c4cfdc0c4c3100c3c3000c7c31
noncomputable def c872tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf003c0cf3038003c00f0cf
noncomputable def c872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c872tl c872tr
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c872t⟩
theorem c872tl_closed : every (GhostNGram.checkLocal c872M c872S 1) c872tl.values = true := by
  decide +kernel
theorem c872tr_closed : every (GhostNGram.checkLocal c872M c872S 1) c872tr.values = true := by
  decide +kernel
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 1) c872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c872tl c872tr (by decide +kernel) c872tl_closed c872tr_closed
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 11982717217
noncomputable def c873tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc3ff303cfc3f3f03f0c3fc30000c0f030fc0c0ff30
noncomputable def c873tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcfd0c3f4f0fd0f3f43c31000c43031030c400f1
noncomputable def c873tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c873tll c873tlr
noncomputable def c873trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0e0fcc8ff320c0383c323fff430323c0c8fc32
noncomputable def c873trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf00f3c33cf03f3ccf030300ccc0303c0c0f0f
noncomputable def c873tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49155) c873trl c873trr
noncomputable def c873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c873tl c873tr
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c873t⟩
theorem c873tll_closed : every (GhostNGram.checkLocal c873M c873S 2) c873tll.values = true := by
  decide +kernel
theorem c873tlr_closed : every (GhostNGram.checkLocal c873M c873S 2) c873tlr.values = true := by
  decide +kernel
theorem c873tl_closed : every (GhostNGram.checkLocal c873M c873S 2) c873tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c873tll c873tlr (by decide +kernel) c873tll_closed c873tlr_closed
theorem c873trl_closed : every (GhostNGram.checkLocal c873M c873S 2) c873trl.values = true := by
  decide +kernel
theorem c873trr_closed : every (GhostNGram.checkLocal c873M c873S 2) c873trr.values = true := by
  decide +kernel
theorem c873tr_closed : every (GhostNGram.checkLocal c873M c873S 2) c873tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49155) c873trl c873trr (by decide +kernel) c873trl_closed c873trr_closed
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 2) c873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c873tl c873tr (by decide +kernel) c873tl_closed c873tr_closed
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 15822717217
noncomputable def c874t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffff003f0c8c0e0ffc0f133f4c3100c3c30f0c7cfd
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c874t⟩
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 1) c874t.values = true := by
  decide +kernel
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 17102717217
noncomputable def c875tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4cfdf3f7c3100c3c3030c40f1
noncomputable def c875tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3fff0033038ccef33b03f
noncomputable def c875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c875tl c875tr
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c875t⟩
theorem c875tl_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tl.values = true := by
  decide +kernel
theorem c875tr_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tr.values = true := by
  decide +kernel
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 1) c875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c875tl c875tr (by decide +kernel) c875tl_closed c875tr_closed
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 18382717217
noncomputable def c876tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbc3d33f7cfdf0c40f100c3c3030c4c3d
noncomputable def c876tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ffc00fc0330fccff
noncomputable def c876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c876tl c876tr
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c876t⟩
theorem c876tl_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tl.values = true := by
  decide +kernel
theorem c876tr_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tr.values = true := by
  decide +kernel
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 1) c876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c876tl c876tr (by decide +kernel) c876tl_closed c876tr_closed
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 463093237
noncomputable def c877tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4c31f0c4c0c00c30300033c0c
noncomputable def c877tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fc0ec00fc32f3c4c0df034c0e
noncomputable def c877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c877tl c877tr
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c877t⟩
theorem c877tl_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tl.values = true := by
  decide +kernel
theorem c877tr_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tr.values = true := by
  decide +kernel
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 1) c877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c877tl c877tr (by decide +kernel) c877tl_closed c877tr_closed
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 463093257
noncomputable def c878tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3100c703130c4c0c00c000cc033c0c
noncomputable def c878tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc0ec00cc32c3c4c0df037c32
noncomputable def c878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c878tl c878tr
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c878t⟩
theorem c878tl_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tl.values = true := by
  decide +kernel
theorem c878tr_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tr.values = true := by
  decide +kernel
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 1) c878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c878tl c878tr (by decide +kernel) c878tl_closed c878tr_closed
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 463093297
noncomputable def c879t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00c003c00fc32f034c3230380f130c7c31f0300300030c0c00c4c0d
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c879t⟩
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 1) c879t.values = true := by
  decide +kernel
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 463093337
noncomputable def c880t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003f00fc323037c0d3038c31f0c4c0c00c000cf0300f1
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c880t⟩
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 1) c880t.values = true := by
  decide +kernel
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 463093357
noncomputable def c881t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00cc0ec00cc323037c0df0c80f130c7c31f0300300030c0c00c400d
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c881t⟩
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 1) c881t.values = true := by
  decide +kernel
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 463093377
noncomputable def c882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3037c3103c400df03003100c000c3030c31
noncomputable def c882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c003c00cc030038c0e00c8c32f0cbc0e
noncomputable def c882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c882tl c882tr
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c882t⟩
theorem c882tl_closed : every (GhostNGram.checkLocal c882M c882S 1) c882tl.values = true := by
  decide +kernel
theorem c882tr_closed : every (GhostNGram.checkLocal c882M c882S 1) c882tr.values = true := by
  decide +kernel
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 1) c882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c882tl c882tr (by decide +kernel) c882tl_closed c882tr_closed
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 463093457
noncomputable def c883t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003f00fc323037c0d3038c31f0c4c3c00c003cf0f00f1
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c883t⟩
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 1) c883t.values = true := by
  decide +kernel
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 463093477
noncomputable def c884t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00fc03f0cbc0d30c8c0e03c4c31f0c4c3c00c003cf0f0c0d
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c884t⟩
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 1) c884t.values = true := by
  decide +kernel
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 463093497
noncomputable def c885t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03c00cc03f0c8c0df034c0e03c4c31f0c4c3c00c003cf0f000d
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c885t⟩
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 1) c885t.values = true := by
  decide +kernel
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 14543117217
noncomputable def c886tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3340ccd0cc3400f13c0343f0d0c0c430f00f3c03330000c0f0300fcc00c31
noncomputable def c886tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fc033f3cf0cf0c33f30c303f00c0cc003fc00c3f323c0c833320c0380f03
noncomputable def c886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c886tl c886tr
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0xf0c0), c886t⟩
theorem c886tl_closed : every (GhostNGram.checkLocal c886M c886S 2) c886tl.values = true := by
  decide +kernel
theorem c886tr_closed : every (GhostNGram.checkLocal c886M c886S 2) c886tr.values = true := by
  decide +kernel
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 2) c886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c886tl c886tr (by decide +kernel) c886tl_closed c886tr_closed
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 463173237
noncomputable def c887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4cccf3300cc00c000cc0330cc
noncomputable def c887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc0ec00fc3d03c70f130f7c32
noncomputable def c887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c887tl c887tr
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c887t⟩
theorem c887tl_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tl.values = true := by
  decide +kernel
theorem c887tr_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tr.values = true := by
  decide +kernel
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 1) c887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c887tl c887tr (by decide +kernel) c887tl_closed c887tr_closed
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 463173277
noncomputable def c888tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c703130c7c313333ccc00c00ccc330031
noncomputable def c888tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cc0e000f003f0c800e30f7c3d30cb00e
noncomputable def c888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c888tl c888tr
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c888t⟩
theorem c888tl_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tl.values = true := by
  decide +kernel
theorem c888tr_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tr.values = true := by
  decide +kernel
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 1) c888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c888tl c888tr (by decide +kernel) c888tl_closed c888tr_closed
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 463173337
noncomputable def c889tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccf4f032003c4f03d3f0f43ccc0c0c4030c000c00c300c3303c31
noncomputable def c889tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0c3ff30ffc0330c0ff3033000ff0033ccc8300e0f038cc03
noncomputable def c889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c889tl c889tr
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c889t⟩
theorem c889tl_closed : every (GhostNGram.checkLocal c889M c889S 2) c889tl.values = true := by
  decide +kernel
theorem c889tr_closed : every (GhostNGram.checkLocal c889M c889S 2) c889tr.values = true := by
  decide +kernel
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 2) c889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c889tl c889tr (by decide +kernel) c889tl_closed c889tr_closed
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 463173437
noncomputable def c890tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c890tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00fc32303b003f0f4cfdf0c40f130f7cfd
noncomputable def c890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c890tl c890tr
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c890t⟩
theorem c890tl_closed : every (GhostNGram.checkLocal c890M c890S 1) c890tl.values = true := by
  decide +kernel
theorem c890tr_closed : every (GhostNGram.checkLocal c890M c890S 1) c890tr.values = true := by
  decide +kernel
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 1) c890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c890tl c890tr (by decide +kernel) c890tl_closed c890tr_closed
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 463173457
noncomputable def c891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003f00fc3230f7c3d3038c31f0c4cfc00c00fcf3f00f1
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c891t⟩
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 1) c891t.values = true := by
  decide +kernel
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 463173477
noncomputable def c892t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00fc03303bc3df0cbc0e03c4c31f0c4cfc00c00fcf3f0c3d
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c892t⟩
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 1) c892t.values = true := by
  decide +kernel
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 8143181217
noncomputable def c893tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff10f0c400f100fc43330000c030300f0c03031
noncomputable def c893tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc320f3f403fd3c0c830fd3f0f4f33d003f40cfd
noncomputable def c893tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c893tll c893tlr
noncomputable def c893trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc033000ff0033300c3cce0c0383c0e0c33833ce
noncomputable def c893trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3333cc30f3033cc00ffcc0ff0c3ff30ccc0f
noncomputable def c893tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49923) c893trl c893trr
noncomputable def c893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c893tl c893tr
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c893t⟩
theorem c893tll_closed : every (GhostNGram.checkLocal c893M c893S 2) c893tll.values = true := by
  decide +kernel
theorem c893tlr_closed : every (GhostNGram.checkLocal c893M c893S 2) c893tlr.values = true := by
  decide +kernel
theorem c893tl_closed : every (GhostNGram.checkLocal c893M c893S 2) c893tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c893tll c893tlr (by decide +kernel) c893tll_closed c893tlr_closed
theorem c893trl_closed : every (GhostNGram.checkLocal c893M c893S 2) c893trl.values = true := by
  decide +kernel
theorem c893trr_closed : every (GhostNGram.checkLocal c893M c893S 2) c893trr.values = true := by
  decide +kernel
theorem c893tr_closed : every (GhostNGram.checkLocal c893M c893S 2) c893tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49923) c893trl c893trr (by decide +kernel) c893trl_closed c893trr_closed
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 2) c893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c893tl c893tr (by decide +kernel) c893tl_closed c893tr_closed
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 20943181217
noncomputable def c894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfd33f4c3d03c43f1f0f7ff030c7cf000c0cf03fc3c31
noncomputable def c894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ffc00fc03c0fcc0e333bffd0ff4ffdf0c8fce
noncomputable def c894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c894tl c894tr
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c894t⟩
theorem c894tl_closed : every (GhostNGram.checkLocal c894M c894S 1) c894tl.values = true := by
  decide +kernel
theorem c894tr_closed : every (GhostNGram.checkLocal c894M c894S 1) c894tr.values = true := by
  decide +kernel
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 1) c894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c894tl c894tr (by decide +kernel) c894tl_closed c894tr_closed
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 463413257
noncomputable def c895tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc034c313cc40f13cc0ccc00c0c300cc0fcc
noncomputable def c895tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30cf0ec00f303fccbcf203370cdf0c8c0e
noncomputable def c895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c895tl c895tr
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c895t⟩
theorem c895tl_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tl.values = true := by
  decide +kernel
theorem c895tr_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tr.values = true := by
  decide +kernel
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 1) c895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c895tl c895tr (by decide +kernel) c895tl_closed c895tr_closed
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 463437257
noncomputable def c896t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00cc033038c32f0c80030034c3103c4ccc00c00cc00c700d
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c896t⟩
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 1) c896t.values = true := by
  decide +kernel
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 463517257
noncomputable def c897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdc3f43fdccf703d0cf40fd3cc4c310cc43cc00c0ccc3f300f1
noncomputable def c897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c3c30f303030ccc33c3bff2303bcf2fcc8cf23fcb003
noncomputable def c897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c897tl c897tr
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c897t⟩
theorem c897tl_closed : every (GhostNGram.checkLocal c897M c897S 1) c897tl.values = true := by
  decide +kernel
theorem c897tr_closed : every (GhostNGram.checkLocal c897M c897S 1) c897tr.values = true := by
  decide +kernel
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 1) c897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c897tl c897tr (by decide +kernel) c897tl_closed c897tr_closed
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 4303365297
noncomputable def c898tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7c3103c70f13333ccc00c00f0c3c0c31
noncomputable def c898tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f333bccec00fc323fc7ff100c8c0e
noncomputable def c898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c898tl c898tr
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c898t⟩
theorem c898tl_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tl.values = true := by
  decide +kernel
theorem c898tr_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tr.values = true := by
  decide +kernel
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 1) c898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c898tl c898tr (by decide +kernel) c898tl_closed c898tr_closed
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 10703365297
noncomputable def c899t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300fc00c00f3038c32f0c8cce0fc4c3103c40cc00c00f03330032
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c899t⟩
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 1) c899t.values = true := by
  decide +kernel
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 23503365297
noncomputable def c900tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc83f1f0c8cf20f30c3100c03f033300f1
noncomputable def c900tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff0033038cce3f3b03f
noncomputable def c900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c900tl c900tr
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c900t⟩
theorem c900tl_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tl.values = true := by
  decide +kernel
theorem c900tr_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tr.values = true := by
  decide +kernel
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 1) c900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c900tl c900tr (by decide +kernel) c900tl_closed c900tr_closed
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 463365337
noncomputable def c901tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8f3103c4fcc00c030c3330c31
noncomputable def c901tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0f303c30cf0ef3cbff2303b003
noncomputable def c901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c901tl c901tr
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c901t⟩
theorem c901tl_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tl.values = true := by
  decide +kernel
theorem c901tr_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tr.values = true := by
  decide +kernel
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 1) c901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c901tl c901tr (by decide +kernel) c901tl_closed c901tr_closed
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 463381357
noncomputable def c902t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fc3230380f100c0ccc30c430d
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c902t⟩
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 1) c902t.values = true := by
  decide +kernel
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 463413357
noncomputable def c903tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c80f10c34c3100c0ccc3f30f31
noncomputable def c903tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0f303c30cf0ef3cbff2303b003
noncomputable def c903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c903tl c903tr
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c903t⟩
theorem c903tl_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tl.values = true := by
  decide +kernel
theorem c903tr_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tr.values = true := by
  decide +kernel
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 1) c903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c903tl c903tr (by decide +kernel) c903tl_closed c903tr_closed
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 463437357
noncomputable def c904tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc32f0c80f10cc4f310c34fcc00c4ccc00c00cc0f30c31
noncomputable def c904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30f3c3000f003cc0fff2303bcf2fcc8cf23fc8f0e
noncomputable def c904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c904tl c904tr
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c904t⟩
theorem c904tl_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tl.values = true := by
  decide +kernel
theorem c904tr_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tr.values = true := by
  decide +kernel
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 1) c904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c904tl c904tr (by decide +kernel) c904tl_closed c904tr_closed
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 463461357
noncomputable def c905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3003303bc0efcf433d3cf7c3233c7c3103c7ccc00c0ccc30c7cf1
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c905t⟩
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 1) c905t.values = true := by
  decide +kernel
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 463501357
noncomputable def c906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c80f10cf4c3100c0ccc3f30f31
noncomputable def c906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0f303c30cf0ef3cbff2303b003
noncomputable def c906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c906tl c906tr
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c906t⟩
theorem c906tl_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tl.values = true := by
  decide +kernel
theorem c906tr_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tr.values = true := by
  decide +kernel
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 1) c906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c906tl c906tr (by decide +kernel) c906tl_closed c906tr_closed
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 463517357
noncomputable def c907tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c32fcc8f3103c433d3f30c3100c0ccc0f30331
noncomputable def c907tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0f303030f0c33038f0ef3c8ff2ffcb003
noncomputable def c907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c907tl c907tr
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c907t⟩
theorem c907tl_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tl.values = true := by
  decide +kernel
theorem c907tr_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tr.values = true := by
  decide +kernel
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c907tl c907tr (by decide +kernel) c907tl_closed c907tr_closed
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 4303365377
noncomputable def c908tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca040556f6ded8000a006e190000037b864b654001fb633950007ed8000000006000006e071802e54001fb6156a0007ed8
noncomputable def c908tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcaac0000e08002edbdca900000dbb3272ab00fdcd12e7203f72a6d9c80fdca9000a00232a405c80fdca955b203f72a739c80fdca9
noncomputable def c908tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 68039297) c908tll c908tlr
noncomputable def c908trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2e72001d5d8aab037b6c2caac006e9b956c800757600000dc245805c8000da20001bdc0e08002800050e000bb81d43800c801bdba
noncomputable def c908trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x156a0000b6f0155bdc2c7cb95037bb370024006dd0ed950000b1fce72001d5d805cef6d5760154000100f3950000b1f
noncomputable def c908tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3134386632054) c908trl c908trr
noncomputable def c908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3112509113218) c908tl c908tr
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xdec00def70dedbb81c0038000), (unpackWindows 13 3 5 0x6739b6725ce556c80b9caacab533955b2a2e5402a80028000), c908t⟩
theorem c908tll_closed : every (GhostNGram.checkLocal c908M c908S 2) c908tll.values = true := by
  decide +kernel
theorem c908tlr_closed : every (GhostNGram.checkLocal c908M c908S 2) c908tlr.values = true := by
  decide +kernel
theorem c908tl_closed : every (GhostNGram.checkLocal c908M c908S 2) c908tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 68039297) c908tll c908tlr (by decide +kernel) c908tll_closed c908tlr_closed
theorem c908trl_closed : every (GhostNGram.checkLocal c908M c908S 2) c908trl.values = true := by
  decide +kernel
theorem c908trr_closed : every (GhostNGram.checkLocal c908M c908S 2) c908trr.values = true := by
  decide +kernel
theorem c908tr_closed : every (GhostNGram.checkLocal c908M c908S 2) c908tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3134386632054) c908trl c908trr (by decide +kernel) c908trl_closed c908trr_closed
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 2) c908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3112509113218) c908tl c908tr (by decide +kernel) c908tl_closed c908tr_closed
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 5583365377
noncomputable def c909tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c4c3cc33f30c0310c3300ccc000c00cf03033003cc
noncomputable def c909tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc803320ccc80f3200fc7303230cc4cf31003c4f032
noncomputable def c909tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c909tll c909tlr
noncomputable def c909trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc000c030e0c3383cceccfcb3ff2cc3c83cf2cf3c8300e
noncomputable def c909trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0fc3f0cc00f30c3f0cc30030f00c30330f03c3
noncomputable def c909tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49155) c909trl c909trr
noncomputable def c909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c909tl c909tr
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c909t⟩
theorem c909tll_closed : every (GhostNGram.checkLocal c909M c909S 2) c909tll.values = true := by
  decide +kernel
theorem c909tlr_closed : every (GhostNGram.checkLocal c909M c909S 2) c909tlr.values = true := by
  decide +kernel
theorem c909tl_closed : every (GhostNGram.checkLocal c909M c909S 2) c909tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c909tll c909tlr (by decide +kernel) c909tll_closed c909tlr_closed
theorem c909trl_closed : every (GhostNGram.checkLocal c909M c909S 2) c909trl.values = true := by
  decide +kernel
theorem c909trr_closed : every (GhostNGram.checkLocal c909M c909S 2) c909trr.values = true := by
  decide +kernel
theorem c909tr_closed : every (GhostNGram.checkLocal c909M c909S 2) c909tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49155) c909trl c909trr (by decide +kernel) c909trl_closed c909trr_closed
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 2) c909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c909tl c909tr (by decide +kernel) c909tl_closed c909tr_closed
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 9423365377
noncomputable def c910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc8cf2f3c83320fc7c32fcc8f3130c43310f3003003c0ccc3f300f1
noncomputable def c910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cfcf0f0c30f0f00fcc0cfcec00cf0e303830e33380c3
noncomputable def c910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c910tl c910tr
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c910t⟩
theorem c910tl_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tl.values = true := by
  decide +kernel
theorem c910tr_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tr.values = true := by
  decide +kernel
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 1) c910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c910tl c910tr (by decide +kernel) c910tl_closed c910tr_closed
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 10703365377
noncomputable def c911tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc4fcc30c4ccc00c00f003303cc
noncomputable def c911tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c8f32fccbc3203c43f130c8332
noncomputable def c911tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c911tll c911tlr
noncomputable def c911trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00ccce3f3830e3fcbff23038f0e
noncomputable def c911trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f30fc33f3c3030f0c30f0f00f
noncomputable def c911tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c911trl c911trr
noncomputable def c911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c911tl c911tr
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c911t⟩
theorem c911tll_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tll.values = true := by
  decide +kernel
theorem c911tlr_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tlr.values = true := by
  decide +kernel
theorem c911tl_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c911tll c911tlr (by decide +kernel) c911tll_closed c911tlr_closed
theorem c911trl_closed : every (GhostNGram.checkLocal c911M c911S 1) c911trl.values = true := by
  decide +kernel
theorem c911trr_closed : every (GhostNGram.checkLocal c911M c911S 1) c911trr.values = true := by
  decide +kernel
theorem c911tr_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c911trl c911trr (by decide +kernel) c911trl_closed c911trr_closed
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 1) c911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c911tl c911tr (by decide +kernel) c911tl_closed c911tr_closed
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 15823365377
noncomputable def c912tlll : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 10 0x1453162c6137000000009b164740a288b162c592908b954003b184dc72a9080001c605000000c61171814000000000001800000005c60706000000031641c18000000a000134454
noncomputable def c912tllr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 9 0xa000082a290000000000c280400000303830a0100000320e0c280451132fd8b168f40a288b184fd6390511321d8b168f41444cb162c5a3d1caa42000000a01
noncomputable def c912tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 89406718444764) c912tlll c912tllr
noncomputable def c912tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 9 0x8b9540039a6f011444cbf62e9ea4428a22c58ba52b90a2888026c5cb24511321d8ba7a91000000026e8e8e40051509fa66e79001453162e9b9e451132c58ba7a91
noncomputable def c912tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 9 0xafd8c22e2a0000000268870580052a00000262200002b16308b8a80000a5c607140e00000422e303808000004d8b20e020000280000050380000ac5907140e
noncomputable def c912tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 95156821509017090) c912tlrl c912tlrr
noncomputable def c912tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 11437310559597105) c912tll c912tlr
noncomputable def c912trll : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 10 0x1445c80004d53188b9540038c80860a29bb184fd8a68511721d8c27eaa1444cbf6309217828a22c58b45c66001453162c8f118511321d8c2485e1444cb163092179caa6e00007626a
noncomputable def c912trlr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 9 0x28a6efd8b162ea0a29bb162c58ba88997ac58b162ea14454bf62c58ba88997a1d8b162ea2265e800ec58ba8511521d8b162ea0a29b8762c58ba851152c58b162ea
noncomputable def c912trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 3985730921194) c912trll c912trlr
noncomputable def c912trrl : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 9 0x28a3c1d8b174cb22e55000001093c0001c00013748b0a28f3184fd32cc005144d8b2221f2265ec27ec58ba80051400000100300145422e30887dcaa80000073433
noncomputable def c912trrr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 9 0x8994909fb1750b226520762c5d42c89948c58b1750b226523f62c5d42c5115cfd8b174d30a28f3f62c5d32c5115c1d8b174d3144573162c5d34c89948003b1750b
noncomputable def c912trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 11439097125106891) c912trrl c912trrr
noncomputable def c912tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 38728853319934698) c912trl c912trr
noncomputable def c912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 89406718098502) c912tl c912tr
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 7 0x1fb184c58c20ec613184fc9b16509fb17ec58b162c43b162009b1001d8b1845c0002708b8c62c8397181c0000e00000), (unpackWindows 8 3 7 0x1445c9172a9caa42288990a288800a280000a00000), c912t⟩
theorem c912tlll_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tlll.values = true := by
  decide +kernel
theorem c912tllr_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tllr.values = true := by
  decide +kernel
theorem c912tll_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 89406718444764) c912tlll c912tllr (by decide +kernel) c912tlll_closed c912tllr_closed
theorem c912tlrl_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tlrl.values = true := by
  decide +kernel
theorem c912tlrr_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tlrr.values = true := by
  decide +kernel
theorem c912tlr_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 95156821509017090) c912tlrl c912tlrr (by decide +kernel) c912tlrl_closed c912tlrr_closed
theorem c912tl_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 11437310559597105) c912tll c912tlr (by decide +kernel) c912tll_closed c912tlr_closed
theorem c912trll_closed : every (GhostNGram.checkLocal c912M c912S 2) c912trll.values = true := by
  decide +kernel
theorem c912trlr_closed : every (GhostNGram.checkLocal c912M c912S 2) c912trlr.values = true := by
  decide +kernel
theorem c912trl_closed : every (GhostNGram.checkLocal c912M c912S 2) c912trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 3985730921194) c912trll c912trlr (by decide +kernel) c912trll_closed c912trlr_closed
theorem c912trrl_closed : every (GhostNGram.checkLocal c912M c912S 2) c912trrl.values = true := by
  decide +kernel
theorem c912trrr_closed : every (GhostNGram.checkLocal c912M c912S 2) c912trrr.values = true := by
  decide +kernel
theorem c912trr_closed : every (GhostNGram.checkLocal c912M c912S 2) c912trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 11439097125106891) c912trrl c912trrr (by decide +kernel) c912trrl_closed c912trrr_closed
theorem c912tr_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 38728853319934698) c912trl c912trr (by decide +kernel) c912trl_closed c912trr_closed
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 2) c912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 89406718098502) c912tl c912tr (by decide +kernel) c912tl_closed c912tr_closed
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
