import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c462M : Machine 4 := unpackMachine4 227893357
noncomputable def c462tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x651269e16600003a78714651200016619448e7859800018740601944800030c000000006000548000180651200006000000078714
noncomputable def c462tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1944ae785b86512e9e0cb19448e785b8651269e16e19449a7832c6512e9e1661944800032c651239e0cb1944ae7832c
noncomputable def c462tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1736423474584) c462tlll c462tllr
noncomputable def c462tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ae7875c015985e37400028e7875c000a69e1d7005660d8dd001533c3a7000560078dd0015803637400560178dd0
noncomputable def c462tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4f0e8150000e80ca040000f0e28100013c38a04b74cf0b9e02dd2001a780b74cf069e02dd2002e7800000003281
noncomputable def c462tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787186989536) c462tlrl c462tlrr
noncomputable def c462tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1736436057528) c462tll c462tlr
noncomputable def c462trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16f85cf09405b80d3c25016f834f09405b8173c252b28002f094aca4f0bc252b28000f094aca0006c252b293c1b09405b8073c25
noncomputable def c462trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x29a7863a000b8741238002807863a000a39e18e8002800048e000a3c6eec40029b1bbb1000abc6eec4aca000048e
noncomputable def c462trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 773667877) c462trll c462trlr
noncomputable def c462trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5b80d84ee2b293c2d338aca4f0e4ce016e01e13b8aca4f064ce000ae9e18e8aca00034ce2b280019338aca000b4ce
noncomputable def c462trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5661d3a630159834e98c0560173a63015985ce98c0560073a63016e05e13b805be1784ee0158000e98c05600d3a63
noncomputable def c462trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24663393518) c462trrl c462trrr
noncomputable def c462tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 719816250) c462trl c462trr
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671104037) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 23 3 5 0xe9e173c1a781cf185e00bc60d801b001e30e9e17302e7834c0698073c3a13c3a785800b9e0c00180018000), (unpackWindows 5 3 5 0xb72b2802b00028000), c462t⟩
theorem c462tlll_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tlll.values = true := by
  decide +kernel
theorem c462tllr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tllr.values = true := by
  decide +kernel
theorem c462tll_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1736423474584) c462tlll c462tllr (by decide +kernel) c462tlll_closed c462tllr_closed
theorem c462tlrl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tlrl.values = true := by
  decide +kernel
theorem c462tlrr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tlrr.values = true := by
  decide +kernel
theorem c462tlr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787186989536) c462tlrl c462tlrr (by decide +kernel) c462tlrl_closed c462tlrr_closed
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1736436057528) c462tll c462tlr (by decide +kernel) c462tll_closed c462tlr_closed
theorem c462trll_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trll.values = true := by
  decide +kernel
theorem c462trlr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trlr.values = true := by
  decide +kernel
theorem c462trl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 773667877) c462trll c462trlr (by decide +kernel) c462trll_closed c462trlr_closed
theorem c462trrl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trrl.values = true := by
  decide +kernel
theorem c462trrr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trrr.values = true := by
  decide +kernel
theorem c462trr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24663393518) c462trrl c462trrr (by decide +kernel) c462trrl_closed c462trrr_closed
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 719816250) c462trl c462trr (by decide +kernel) c462trl_closed c462trr_closed
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 2) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671104037) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 419893357
noncomputable def c463tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3103c7cf0ffc030c0cc0f3000c0c30f0c3f30
noncomputable def c463tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0f003cc0f0c33c08c3e3334fcd3008f3e
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c463t⟩
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tl.values = true := by
  decide +kernel
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tr.values = true := by
  decide +kernel
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 547893357
noncomputable def c464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd0c3003103c7cf000c3c30fcc3ff0
noncomputable def c464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0f303c30cf3e3008f0230fb003
noncomputable def c464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c464tl c464tr
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c464t⟩
theorem c464tl_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tl.values = true := by
  decide +kernel
theorem c464tr_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tr.values = true := by
  decide +kernel
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c464tl c464tr (by decide +kernel) c464tl_closed c464tr_closed
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 739893357
noncomputable def c465tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3300c3fc0cf0f3c3ff03cc0330ccc0c3000c3030f0c3f30
noncomputable def c465tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1c3c4c3100c7031f0c7f0c333330cf03030c3c30fcc
noncomputable def c465tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c465tll c465tlr
noncomputable def c465trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cdcf34ccd03370cdf337c0d0c3700df3c400d303730d
noncomputable def c465trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f3cfcf0333cfbf3ecccff0230fbc02ff34c023c0bc3e
noncomputable def c465tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c465trl c465trr
noncomputable def c465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c465tl c465tr
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c465t⟩
theorem c465tll_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tll.values = true := by
  decide +kernel
theorem c465tlr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tlr.values = true := by
  decide +kernel
theorem c465tl_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c465tll c465tlr (by decide +kernel) c465tll_closed c465tlr_closed
theorem c465trl_closed : every (GhostNGram.checkLocal c465M c465S 1) c465trl.values = true := by
  decide +kernel
theorem c465trr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465trr.values = true := by
  decide +kernel
theorem c465tr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c465trl c465trr (by decide +kernel) c465trl_closed c465trr_closed
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c465tl c465tr (by decide +kernel) c465tl_closed c465tr_closed
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 803893357
noncomputable def c466tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0c73c31fc0c730313c0c40c31f0c30030c30c30c00c000c0f030f00303031
noncomputable def c466tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303cfc0f30c0f8f302fcc0bc033fc00b30cd3c00b300dff0c400f10c3343302
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c466t⟩
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tl.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tr.values = true := by
  decide +kernel
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 2) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 867893357
noncomputable def c467tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff0c43c31cf0c4fc3130c33c30c000c0f03000c300c31
noncomputable def c467tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0f30c0fb303e303ccf3020c33730cd0cc0bf302
noncomputable def c467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c467tl c467tr
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c467t⟩
theorem c467tl_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tl.values = true := by
  decide +kernel
theorem c467tr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tr.values = true := by
  decide +kernel
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 2) c467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c467tl c467tr (by decide +kernel) c467tl_closed c467tr_closed
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 1059893357
noncomputable def c468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3103c4ff0ffc030cfcc0cf000c3c300cc3cf0
noncomputable def c468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf033cccf0f33c08c3e0f34fcd3008f3e
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c468t⟩
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tl.values = true := by
  decide +kernel
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tr.values = true := by
  decide +kernel
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 1123893357
noncomputable def c469tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c30c0cf03030cf3c3ff000c3c30fcc000c
noncomputable def c469tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xdf3c4ff1ffc40f1f333fcc00c4cf1
noncomputable def c469tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c469tll c469tlr
noncomputable def c469trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf023f37fcd3008ccdf034f0dfc37ccd
noncomputable def c469trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3c0cf333c3cfcfef0f8f3efcfbffe
noncomputable def c469tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c469trl c469trr
noncomputable def c469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c469tl c469tr
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c469t⟩
theorem c469tll_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tll.values = true := by
  decide +kernel
theorem c469tlr_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tlr.values = true := by
  decide +kernel
theorem c469tl_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c469tll c469tlr (by decide +kernel) c469tll_closed c469tlr_closed
theorem c469trl_closed : every (GhostNGram.checkLocal c469M c469S 1) c469trl.values = true := by
  decide +kernel
theorem c469trr_closed : every (GhostNGram.checkLocal c469M c469S 1) c469trr.values = true := by
  decide +kernel
theorem c469tr_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c469trl c469trr (by decide +kernel) c469trl_closed c469trr_closed
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c469tl c469tr (by decide +kernel) c469tl_closed c469tr_closed
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 101493357
noncomputable def c470tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2be98859b000006216814000001e2050afa5a166c07ed60000600afa000040c000000006036f30000180015600006000005a16814
noncomputable def c470tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7ed7884e781fb580039e07ed601ce781fb5da139e07ed70b42761fb58f109d82be839e1b00afa42786c02be939e1b01fb5cf109d8
noncomputable def c470tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 754304124608) c470tlll c470tllr
noncomputable def c470tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7ede39e21b0057807886c7ede01e21b00578e7886c7edf685a1b0057e21686c7ed709ce781fb5ce739e0015f685a1b1fb7e21686c
noncomputable def c470tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xafd8003c2d00003c40a05fb78003d99000a000f0b400000032817edf09e21b0057ce7886c7edf39e21b000042d0281
noncomputable def c470tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23557802092) c470tlrl c470tlrr
noncomputable def c470tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2179039967712) c470tll c470tlr
noncomputable def c470trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdbf709cf0b4afd8e73c2ddbf639cf0b4afdc273c2ddbf7684f0b4afde213c2d2bf601cf0b76fd8073c2d2bf7684f0b76fde213c2d
noncomputable def c470trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdbf73c42cf76fd8f10b3d000b3c42cf4afdcf10b3ddbf70b42cf40028f10b3ddbf739cf0b4002c2d0b3d2bf70b42cf4afd8f10b3d
noncomputable def c470trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 755325418541) c470trll c470trlr
noncomputable def c470trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2bf639e16d8afdda165b62bf788596d8afd80785b6000a000163b6fd800058e015f0b377440578f0ddd1015f3c37744afd80007a2
noncomputable def c470trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x578003a63015f0b4296c0578f10a5b015f3c4296c00280787c22bf739e16d8002da167c2000b8859f09fb78000303
noncomputable def c470trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 755312854454) c470trrl c470trrr
noncomputable def c470tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23488138705) c470trl c470trr
noncomputable def c470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3778900147245) c470tl c470tr
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x4e7884f039e003c6216b42d39ce1398e73c427684c039cf101e210b400018000), (unpackWindows 6 3 5 0x36fd95fb7ede02bc0028000), c470t⟩
theorem c470tlll_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tlll.values = true := by
  decide +kernel
theorem c470tllr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tllr.values = true := by
  decide +kernel
theorem c470tll_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 754304124608) c470tlll c470tllr (by decide +kernel) c470tlll_closed c470tllr_closed
theorem c470tlrl_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tlrl.values = true := by
  decide +kernel
theorem c470tlrr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tlrr.values = true := by
  decide +kernel
theorem c470tlr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23557802092) c470tlrl c470tlrr (by decide +kernel) c470tlrl_closed c470tlrr_closed
theorem c470tl_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2179039967712) c470tll c470tlr (by decide +kernel) c470tll_closed c470tlr_closed
theorem c470trll_closed : every (GhostNGram.checkLocal c470M c470S 2) c470trll.values = true := by
  decide +kernel
theorem c470trlr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470trlr.values = true := by
  decide +kernel
theorem c470trl_closed : every (GhostNGram.checkLocal c470M c470S 2) c470trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 755325418541) c470trll c470trlr (by decide +kernel) c470trll_closed c470trlr_closed
theorem c470trrl_closed : every (GhostNGram.checkLocal c470M c470S 2) c470trrl.values = true := by
  decide +kernel
theorem c470trrr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470trrr.values = true := by
  decide +kernel
theorem c470trr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 755312854454) c470trrl c470trrr (by decide +kernel) c470trrl_closed c470trrr_closed
theorem c470tr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23488138705) c470trl c470trr (by decide +kernel) c470trl_closed c470trr_closed
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 2) c470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3778900147245) c470tl c470tr (by decide +kernel) c470tl_closed c470tr_closed
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 165493357
noncomputable def c471t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c30c30cd0ccc8303e030c400f1000c0f03000c33c00d
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c471t⟩
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 2) c471t.values = true := by
  decide +kernel
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 229493357
noncomputable def c472tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c333f0cfcc0ff30cc3c0fc30cccc0f030000c33030cf0c0f330
noncomputable def c472tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c7c00dccf333fcc030c73f0ccc330030ccc0333c0cccc333ccc
noncomputable def c472tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c472tll c472tlr
noncomputable def c472trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00f8303ef3f3433320fccbcccd0f337c0cdf0c37cf0d0c337c3cd
noncomputable def c472trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3c33ff0fcffe3c30cfcc3f03fbccfe0f0fbc33ef3cfbc3fe
noncomputable def c472tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248894) c472trl c472trr
noncomputable def c472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248845) c472tl c472tr
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3f00), c472t⟩
theorem c472tll_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tll.values = true := by
  decide +kernel
theorem c472tlr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tlr.values = true := by
  decide +kernel
theorem c472tl_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c472tll c472tlr (by decide +kernel) c472tll_closed c472tlr_closed
theorem c472trl_closed : every (GhostNGram.checkLocal c472M c472S 2) c472trl.values = true := by
  decide +kernel
theorem c472trr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472trr.values = true := by
  decide +kernel
theorem c472tr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248894) c472trl c472trr (by decide +kernel) c472trl_closed c472trr_closed
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 2) c472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248845) c472tl c472tr (by decide +kernel) c472tl_closed c472tr_closed
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 421493357
noncomputable def c473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c430c3c30031f3c3ff000c3c30fcc0c0c
noncomputable def c473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0fc03fc0fcc33cc8c3e3334fcd30c8f3e
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c473t⟩
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tl.values = true := by
  decide +kernel
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tr.values = true := by
  decide +kernel
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 485493357
noncomputable def c474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303430c00c40f1f3c3ff000c3c30fcc000c
noncomputable def c474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0fc03fc0fcc33cc8c3e3334fcd30c8f3e
noncomputable def c474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c474tl c474tr
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c474t⟩
theorem c474tl_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tl.values = true := by
  decide +kernel
theorem c474tr_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tr.values = true := by
  decide +kernel
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c474tl c474tr (by decide +kernel) c474tl_closed c474tr_closed
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 549493357
noncomputable def c475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd0c3003103c7cf000c3c30fcc3ff0
noncomputable def c475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0ff03f30cf3e30c8f3230fbc03
noncomputable def c475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c475tl c475tr
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c475t⟩
theorem c475tl_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tl.values = true := by
  decide +kernel
theorem c475tr_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tr.values = true := by
  decide +kernel
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c475tl c475tr (by decide +kernel) c475tl_closed c475tr_closed
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 741493357
noncomputable def c476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3403103c7ccc3c33f0cff33c0c0030c0cf3c0030f0c3f30ffc030c
noncomputable def c476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33cf8f3230fbc33ff37ccd3f37f0df034f0d3334c32
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c476t⟩
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tl.values = true := by
  decide +kernel
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tr.values = true := by
  decide +kernel
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 805493357
noncomputable def c477tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc31003c4030c000c7f0310c030f00c000c0f03000033f00c
noncomputable def c477tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0333c3cc33320c0f8f0330c33430320c034f00dfc037f032
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c477t⟩
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tl.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tr.values = true := by
  decide +kernel
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 2) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 869493357
noncomputable def c478tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4b53093a4d0054ba4e9344b52e93a4d0054c24e9340000e939450000424e5140000000060005380001804b4e00006000000070514
noncomputable def c478tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6a5b2749c95a96800381d000b2749c94a96c9d272500003828a04002800381d4b5201c24d0000000328100012728a04a96800381d
noncomputable def c478tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22683257140) c478tll c478tlr
noncomputable def c478trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6a5ae939328002c24e4aa000a01c12a8a96ba4e4ca2a5a0000e39a96800038e2a5a3849c95a968e12725000a0000e38002ba4e4aa
noncomputable def c478trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x12d480036c301523849aed2d48e126bb0152000db0c054c9d26bb6a5b0939328a9680704ca6a5a01c13292d4c9d26bb
noncomputable def c478tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727663830218) c478trl c478trr
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 685844261) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x384a4e90070849ce9380018000), (unpackWindows 6 3 5 0x1a96952d4b5202a40028000), c478t⟩
theorem c478tll_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tll.values = true := by
  decide +kernel
theorem c478tlr_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tlr.values = true := by
  decide +kernel
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22683257140) c478tll c478tlr (by decide +kernel) c478tll_closed c478tlr_closed
theorem c478trl_closed : every (GhostNGram.checkLocal c478M c478S 2) c478trl.values = true := by
  decide +kernel
theorem c478trr_closed : every (GhostNGram.checkLocal c478M c478S 2) c478trr.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727663830218) c478trl c478trr (by decide +kernel) c478trl_closed c478trr_closed
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 2) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 685844261) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 1061493357
noncomputable def c479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4ccc3f30031f3c3ff000c3c30fcc030c
noncomputable def c479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfc33fccfcf33cc8c3e3334fcd30c8f3e
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c479t⟩
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tl.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tr.values = true := by
  decide +kernel
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 1125493357
noncomputable def c480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd0c3003103c7cf000c3c30fcc3ff0
noncomputable def c480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3ccf3e30c8f3230fbc33
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c480t⟩
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tl.values = true := by
  decide +kernel
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tr.values = true := by
  decide +kernel
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 1189493357
noncomputable def c481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3103c7ccc0c33f0cff33ff00033f3000c3c30f3c3c0c
noncomputable def c481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcfc3333f8ffefcccf3230f8fcd3c34ccd30c8f3e
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c481t⟩
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tl.values = true := by
  decide +kernel
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tr.values = true := by
  decide +kernel
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 163893377
noncomputable def c482t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c0c020c0f800f1000c0f03000c3030cd
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c482t⟩
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 2) c482t.values = true := by
  decide +kernel
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 611893377
noncomputable def c483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30330f8fcd0008f3e03c7ff00c33f3000c3c30f3c0ccd
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c483t⟩
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  decide +kernel
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 803893377
noncomputable def c484tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfc3f3f03f3c0f0f0fc3c3fcf00fcc03330fccc3f030000c0f03000cc3ff30
noncomputable def c484tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ffcc003c7fcccffc33f0ccfcf33f30c03c30030cfffc3f00c0cc303f0c
noncomputable def c484tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c484tll c484tlr
noncomputable def c484trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffcd03008f3cd3f33433cd0ff3430cd3c33433f1033c43cf10ffc40ccd
noncomputable def c484trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33303cccf3fe3c3f8fcfe3fff8f33e0fcf8fc3e3c0f80c3e0ccf8ff3e
noncomputable def c484tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c484trl c484trr
noncomputable def c484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c484tl c484tr
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c484t⟩
theorem c484tll_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tll.values = true := by
  decide +kernel
theorem c484tlr_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tlr.values = true := by
  decide +kernel
theorem c484tl_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c484tll c484tlr (by decide +kernel) c484tll_closed c484tlr_closed
theorem c484trl_closed : every (GhostNGram.checkLocal c484M c484S 2) c484trl.values = true := by
  decide +kernel
theorem c484trr_closed : every (GhostNGram.checkLocal c484M c484S 2) c484trr.values = true := by
  decide +kernel
theorem c484tr_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c484trl c484trr (by decide +kernel) c484trl_closed c484trr_closed
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 2) c484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c484tl c484tr (by decide +kernel) c484tl_closed c484tr_closed
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 1251893377
noncomputable def c485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc33303ccf3e0008c3e00ccccd0c300f1f3c0030f0c3f30ffc0fcd
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c485t⟩
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  decide +kernel
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 100693377
noncomputable def c486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80030008ccd3f34c3e0c33cf0ffc033000c3c30fcc00f1
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c486t⟩
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  decide +kernel
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 228693377
noncomputable def c487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80030c08fcd0008c3e03c7ff00c33f3000c3c30f3c0ccd
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c487t⟩
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  decide +kernel
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 420693377
noncomputable def c488t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e000c0023334fcd30fbff00c33f3000c3c30f3c00f1
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c488t⟩
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  decide +kernel
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 548693377
noncomputable def c489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e000c0023334fcd30fbff00c33f3000c3c30f3c00f1
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c489t⟩
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  decide +kernel
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 612693377
noncomputable def c490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e000c0023334fcd30fbff00c33f3000c3c30f3c00f1
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c490t⟩
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  decide +kernel
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 740693377
noncomputable def c491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f30f3c033000c0c30f0c0f30
noncomputable def c491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc3e3cf8fcd03c40cd3334002
noncomputable def c491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c491tl c491tr
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c491t⟩
theorem c491tl_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tl.values = true := by
  decide +kernel
theorem c491tr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tr.values = true := by
  decide +kernel
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c491tl c491tr (by decide +kernel) c491tl_closed c491tr_closed
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 1060693377
noncomputable def c492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf333c0c0c33f0c03c3cf000c3c30fcc3ff0
noncomputable def c492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf3e33f8ffe3f3400203c43f13334c3e
noncomputable def c492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c492tl c492tr
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c492t⟩
theorem c492tl_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tl.values = true := by
  decide +kernel
theorem c492tr_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tr.values = true := by
  decide +kernel
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c492tl c492tr (by decide +kernel) c492tl_closed c492tr_closed
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 1124693377
noncomputable def c493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e00cc0023334fcd30fbff00c33f3000c3c30f3c00f1
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c493t⟩
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  decide +kernel
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 1188693377
noncomputable def c494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3333cf80330308fcd0008c3e03c7ff00c33f3000c3c30f3c0ccd
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c494t⟩
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  decide +kernel
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 1252693377
noncomputable def c495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f300cc0f330f8fcd0008f3e03c7ff00c33f3000c3c30f3c0ccd
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c495t⟩
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  decide +kernel
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 165493377
noncomputable def c496tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc334c0f1f03c430cd30c33c30c000c0f03000c3000f1
noncomputable def c496tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f303cc0f833033cc0ffc320f0cb3c323f0c8303e
noncomputable def c496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c496tl c496tr
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c496t⟩
theorem c496tl_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tl.values = true := by
  decide +kernel
theorem c496tr_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tr.values = true := by
  decide +kernel
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 2) c496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c496tl c496tr (by decide +kernel) c496tl_closed c496tr_closed
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 805493377
noncomputable def c497tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc0f330fccc00330000c0f030fc0c03330
noncomputable def c497tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc0f3f0fcfc0fcf0ffcc0f0f0fc3c3fcf0
noncomputable def c497tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65328) c497tlll c497tllr
noncomputable def c497tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc300f0c0fc30f30cfc030030c0cc33f30c
noncomputable def c497tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c4f0f1033c7ffccfc333fcccfcf3000f1
noncomputable def c497tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261900) c497tlrl c497tlrr
noncomputable def c497tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c497tll c497tlr
noncomputable def c497trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3343ccd3f337f0cd3ffc430cd3c3340ccd
noncomputable def c497trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0f80c320c0f8ffcd3cf37f3cd0ff37ffcd
noncomputable def c497trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c497trll c497trlr
noncomputable def c497trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfccffffe0cccffcfeffcfbf0fefcff83f3e3ccfbf33eff0f80c3e0f0f8fc3e0ccf8ff3e
noncomputable def c497tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c497trl c497trr
noncomputable def c497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c497tl c497tr
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xfcf0c0), c497t⟩
theorem c497tlll_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tlll.values = true := by
  decide +kernel
theorem c497tllr_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tllr.values = true := by
  decide +kernel
theorem c497tll_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65328) c497tlll c497tllr (by decide +kernel) c497tlll_closed c497tllr_closed
theorem c497tlrl_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tlrl.values = true := by
  decide +kernel
theorem c497tlrr_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tlrr.values = true := by
  decide +kernel
theorem c497tlr_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261900) c497tlrl c497tlrr (by decide +kernel) c497tlrl_closed c497tlrr_closed
theorem c497tl_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c497tll c497tlr (by decide +kernel) c497tll_closed c497tlr_closed
theorem c497trll_closed : every (GhostNGram.checkLocal c497M c497S 2) c497trll.values = true := by
  decide +kernel
theorem c497trlr_closed : every (GhostNGram.checkLocal c497M c497S 2) c497trlr.values = true := by
  decide +kernel
theorem c497trl_closed : every (GhostNGram.checkLocal c497M c497S 2) c497trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c497trll c497trlr (by decide +kernel) c497trll_closed c497trlr_closed
theorem c497trr_closed : every (GhostNGram.checkLocal c497M c497S 2) c497trr.values = true := by
  decide +kernel
theorem c497tr_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c497trl c497trr (by decide +kernel) c497trl_closed c497trr_closed
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 2) c497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c497tl c497tr (by decide +kernel) c497tl_closed c497tr_closed
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 102293377
noncomputable def c498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80c300c8ccd3f34c3e0c33ff00033f3000c3c30f3c00f1
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c498t⟩
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  decide +kernel
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 166293377
noncomputable def c499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc330f8f3e3f3430d333403203c7ff00c33f3000c3c30f3c000d
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c499t⟩
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  decide +kernel
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 230293377
noncomputable def c500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff00c30cf0f3c0ff00cc0f3000c0c30f0c3f30
noncomputable def c500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc3e0cf8f3e3f340320334ccd0f3403e
noncomputable def c500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c500tl c500tr
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c500t⟩
theorem c500tl_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tl.values = true := by
  decide +kernel
theorem c500tr_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tr.values = true := by
  decide +kernel
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c500tl c500tr (by decide +kernel) c500tl_closed c500tr_closed
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 422293377
noncomputable def c501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80c300c8ccd3f34c3e0c33cf0ffc033000c3c30fcc00f1
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c501t⟩
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  decide +kernel
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 550293377
noncomputable def c502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80c30cc8fcd00c8c3e03c7ff00c33f3000c3c30f3c0ccd
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c502t⟩
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  decide +kernel
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 614293377
noncomputable def c503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3000c30330f8fcd00c8f3e03c7ff00c33f3000c3c30f3c0ccd
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c503t⟩
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  decide +kernel
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 742293377
noncomputable def c504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cf0ffc0c0c0cc0f3000c0c30f0c3f30
noncomputable def c504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300f8c3e3cf8fcd03c40cd3334032
noncomputable def c504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c504tl c504tr
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c504t⟩
theorem c504tl_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tl.values = true := by
  decide +kernel
theorem c504tr_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tr.values = true := by
  decide +kernel
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c504tl c504tr (by decide +kernel) c504tl_closed c504tr_closed
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 806293377
noncomputable def c505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccc3e3cf8fcd3c34ccd00c80f1003030cf3c0030f0c3f30ffc0c0d
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c505t⟩
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  decide +kernel
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 870293377
noncomputable def c506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e03cc0323334fcd30fbff00c33f3000c3c30f3c00f1
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c506t⟩
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  decide +kernel
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 1062293377
noncomputable def c507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf333c0c0c33f0cf3c03f000c3c30fcc3ff0
noncomputable def c507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccf3e33f8ffe3f3403203c43f13334c3e
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c507t⟩
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tl.values = true := by
  decide +kernel
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tr.values = true := by
  decide +kernel
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 1126293377
noncomputable def c508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3030cfc33cccf3c3ff000c3c30fcc3c0c
noncomputable def c508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33cf8cfe3ff80320fc4ccd3f34c3e
noncomputable def c508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c508tl c508tr
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c508t⟩
theorem c508tl_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tl.values = true := by
  decide +kernel
theorem c508tr_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tr.values = true := by
  decide +kernel
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c508tl c508tr (by decide +kernel) c508tl_closed c508tr_closed
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 1190293377
noncomputable def c509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33cf80f30fc8fcd00c8c3e03c7ff00c33f3000c3c30f3c0ccd
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c509t⟩
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  decide +kernel
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 1254293377
noncomputable def c510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f330f8fcd00c8f3e03c7ff00c33f3000c3c30f3c0ccd
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c510t⟩
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  decide +kernel
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 99253397
noncomputable def c511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e000cfcd03c4ccd30fbcf0ffc033000c3c30fcc030c
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c511t⟩
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  decide +kernel
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 163573397
noncomputable def c512tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc033303ccc03f300f0c0fc30000c030303c0c00330
noncomputable def c512tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300340f31003c40cf100c300f0c3f3c0f3f03ffc00331
noncomputable def c512tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61680) c512tll c512tlr
noncomputable def c512trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf34cccd0f334c3cd3033430cd30c34cf0d003340ccd
noncomputable def c512trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c3c3e0ccf83f3e0cf083fc20ff3430c20f308303e
noncomputable def c512tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c512trl c512trr
noncomputable def c512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c512tl c512tr
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c512t⟩
theorem c512tll_closed : every (GhostNGram.checkLocal c512M c512S 2) c512tll.values = true := by
  decide +kernel
theorem c512tlr_closed : every (GhostNGram.checkLocal c512M c512S 2) c512tlr.values = true := by
  decide +kernel
theorem c512tl_closed : every (GhostNGram.checkLocal c512M c512S 2) c512tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61680) c512tll c512tlr (by decide +kernel) c512tll_closed c512tlr_closed
theorem c512trl_closed : every (GhostNGram.checkLocal c512M c512S 2) c512trl.values = true := by
  decide +kernel
theorem c512trr_closed : every (GhostNGram.checkLocal c512M c512S 2) c512trr.values = true := by
  decide +kernel
theorem c512tr_closed : every (GhostNGram.checkLocal c512M c512S 2) c512tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c512trl c512trr (by decide +kernel) c512trl_closed c512trr_closed
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 2) c512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c512tl c512tr (by decide +kernel) c512tl_closed c512tr_closed
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 164213397
noncomputable def c513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x331003030c00c7cf000c3c30fcc3ff0
noncomputable def c513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f08c3e3cf8f023334fcd3008cc2
noncomputable def c513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c513tl c513tr
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c513t⟩
theorem c513tl_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tl.values = true := by
  decide +kernel
theorem c513tr_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tr.values = true := by
  decide +kernel
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c513tl c513tr (by decide +kernel) c513tl_closed c513tr_closed
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 164373397
noncomputable def c514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x340310cc40f1f3c3ff000c3c30fcc030c
noncomputable def c514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f08c3e3cf8f023334fcd3008cc2
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c514t⟩
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tl.values = true := by
  decide +kernel
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tr.values = true := by
  decide +kernel
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 164533397
noncomputable def c515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x310cc7ff0f3c0ff00c30f30fcc3c3000c0c300cc0cf0
noncomputable def c515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e000cc3e3f0803e0cf8c023c083cd0334ccd3f34cc2
noncomputable def c515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c515tl c515tr
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c515t⟩
theorem c515tl_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tl.values = true := by
  decide +kernel
theorem c515tr_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tr.values = true := by
  decide +kernel
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c515tl c515tr (by decide +kernel) c515tl_closed c515tr_closed
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 165973397
noncomputable def c516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c430c00c4331fcc3cf000c3c300cc3ff0
noncomputable def c516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff230f8f3e30c8f3233343cd3f34cf2
noncomputable def c516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c516tl c516tr
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c516t⟩
theorem c516tl_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tl.values = true := by
  decide +kernel
theorem c516tr_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tr.values = true := by
  decide +kernel
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c516tl c516tr (by decide +kernel) c516tl_closed c516tr_closed
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 227573397
noncomputable def c517t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c03020c0f800f1000c0f03000c3030cd
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c517t⟩
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 2) c517t.values = true := by
  decide +kernel
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 228213397
noncomputable def c518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80030c08fcd0008c3e03c7ff00c33f3000c3c30f3c0ccd
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c518t⟩
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  decide +kernel
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 228373397
noncomputable def c519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd0c3003103c7cf000c3c30fcc3ff0
noncomputable def c519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3e3cf83023f340023008f02
noncomputable def c519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c519tl c519tr
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c519t⟩
theorem c519tl_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tl.values = true := by
  decide +kernel
theorem c519tr_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tr.values = true := by
  decide +kernel
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c519tl c519tr (by decide +kernel) c519tl_closed c519tr_closed
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 228533397
noncomputable def c520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80030c08fcd0008c3e03c7ff00c33f3000c3c30f3c0ccd
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c520t⟩
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  decide +kernel
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 228693397
noncomputable def c521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80030c08fcd0008c3e03c7ff00c33f3000c3c30f3c0ccd
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c521t⟩
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  decide +kernel
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 229013397
noncomputable def c522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc0cf0f3c0ff00cc0f3000c0c30f0c3f30
noncomputable def c522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33230f8f3e0f34fcd03c40cd3334032
noncomputable def c522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c522tl c522tr
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c522t⟩
theorem c522tl_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tl.values = true := by
  decide +kernel
theorem c522tr_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tr.values = true := by
  decide +kernel
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c522tl c522tr (by decide +kernel) c522tl_closed c522tr_closed
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 229973397
noncomputable def c523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80030cc8fcd00c8c3e03c7ff00c33f3000c3c30f3c0ccd
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c523t⟩
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  decide +kernel
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 230133397
noncomputable def c524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3e3cf80f200c83320fc8ccd0c300f1f3c0030f0c3f30ffc0fcd
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c524t⟩
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  decide +kernel
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 230293397
noncomputable def c525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc300f1f3c0ff0ffc0f30fcc3c3000c0c300cc0cf0
noncomputable def c525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3030cc3e0cf8f3e00c833233343cd3f3403e
noncomputable def c525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c525tl c525tr
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c525t⟩
theorem c525tl_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tl.values = true := by
  decide +kernel
theorem c525tr_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tr.values = true := by
  decide +kernel
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c525tl c525tr (by decide +kernel) c525tl_closed c525tr_closed
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 419253397
noncomputable def c526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf80033334fcd30fbff00c33f3000c3c30f3c00f1
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c526t⟩
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  decide +kernel
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 483573397
noncomputable def c527tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xba68008bd00156045e700055dd179c00157785e700000007871400000000600055800018000010bc06000005e78714
noncomputable def c527tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa000f0b74da000040d0001785e0540005e032812e9b0ba2f40002a2f0be80000000ca0400061c6281
noncomputable def c527tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 800645352400) c527tll c527tlr
noncomputable def c527trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2800058ed368045d1374da5d1744dd369785d13405d00786b9000b0bcf0b405d01178350175745e0d405d5e786b9
noncomputable def c527trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x13c38c0cba6c2f3a6200003c38c0cba68003a62000b0bc16380028f0ed1a000b3c3b468ba6a2f3a62
noncomputable def c527tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 707724686) c527trl c527trr
noncomputable def c527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 707738669) c527tl c527tr
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xbcf001e2f0bdd17022f0bcd179c2f045e13c3878742e845d000200018000), (unpackWindows 4 3 5 0x1745d340028000), c527t⟩
theorem c527tll_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tll.values = true := by
  decide +kernel
theorem c527tlr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tlr.values = true := by
  decide +kernel
theorem c527tl_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 800645352400) c527tll c527tlr (by decide +kernel) c527tll_closed c527tlr_closed
theorem c527trl_closed : every (GhostNGram.checkLocal c527M c527S 2) c527trl.values = true := by
  decide +kernel
theorem c527trr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527trr.values = true := by
  decide +kernel
theorem c527tr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 707724686) c527trl c527trr (by decide +kernel) c527trl_closed c527trr_closed
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 2) c527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 707738669) c527tl c527tr (by decide +kernel) c527tl_closed c527tr_closed
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 483733397
noncomputable def c528tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x6a199cad60525c595307e50036501f9565594000058c0c00000340a140000000c005240003006890000c00001540a14
noncomputable def c528tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x126800d0250002861404001c58c15005003409400000c501392ae2a5a0539999c7c7e572b6620000c0c501
noncomputable def c528tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 61340920168) c528tll c528tlr
noncomputable def c528trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x540a386801400090e49a000243801563090e39f0d99a54e7d56669514e4297d2453a2a5f4949a72b8a14e7eb66695
noncomputable def c528trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x1667163b39f5509698e7eb8a5a600040a180d269c5a15614e55048a8e4800da423925956908e7c3425a6
noncomputable def c528tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 22417773098) c528trl c528trr
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 358961189) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 2 6 0x72b666ae299cad95590d97165955500d058c40a003000), (unpackWindows 6 2 6 0x39f49a39214e005000), c528t⟩
theorem c528tll_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tll.values = true := by
  decide +kernel
theorem c528tlr_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tlr.values = true := by
  decide +kernel
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 61340920168) c528tll c528tlr (by decide +kernel) c528tll_closed c528tlr_closed
theorem c528trl_closed : every (GhostNGram.checkLocal c528M c528S 1) c528trl.values = true := by
  decide +kernel
theorem c528trr_closed : every (GhostNGram.checkLocal c528M c528S 1) c528trr.values = true := by
  decide +kernel
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 22417773098) c528trl c528trr (by decide +kernel) c528trl_closed c528trr_closed
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 358961189) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 484213397
noncomputable def c529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3e3cf8c023334fcd3c08031003030cf3c0030f0c3f30ffc00f1
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c529t⟩
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  decide +kernel
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 484373397
noncomputable def c530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3e3cf8c023334fcd3c080f10c30031f3c0030f0c3f30ffc000d
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c530t⟩
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  decide +kernel
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 484533397
noncomputable def c531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7cf0ffc030c0cc0f3000c0c30f0c3f30
noncomputable def c531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f8c3e3cf8c020334ccd3f34f02
noncomputable def c531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c531tl c531tr
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c531t⟩
theorem c531tl_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tl.values = true := by
  decide +kernel
theorem c531tr_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tr.values = true := by
  decide +kernel
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c531tl c531tr (by decide +kernel) c531tl_closed c531tr_closed
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 485013397
noncomputable def c532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330f8f3e30c8ccd3f34f3200c7ff00c33f3000c3c30f3c00f1
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c532t⟩
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  decide +kernel
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 485493397
noncomputable def c533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0d3c3430c00c40f1f3c3ff000c3c30fcc000c
noncomputable def c533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0fc03fc0fcc330f8f3e3f34c323cc8003
noncomputable def c533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c533tl c533tr
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c533t⟩
theorem c533tl_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tl.values = true := by
  decide +kernel
theorem c533tr_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tr.values = true := by
  decide +kernel
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c533tl c533tr (by decide +kernel) c533tl_closed c533tr_closed
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 485813397
noncomputable def c534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc430c0333cf000c3c30fcc3ff0
noncomputable def c534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cf3e000cf323334fcd30c8c3e
noncomputable def c534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c534tl c534tr
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c534t⟩
theorem c534tl_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tl.values = true := by
  decide +kernel
theorem c534tr_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tr.values = true := by
  decide +kernel
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c534tl c534tr (by decide +kernel) c534tl_closed c534tr_closed
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 485973397
noncomputable def c535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc7ff00c33f3000c3c300cc3cf0
noncomputable def c535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3e3cf8c320334ccd3f34f32
noncomputable def c535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c535tl c535tr
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c535t⟩
theorem c535tl_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tl.values = true := by
  decide +kernel
theorem c535tr_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tr.values = true := by
  decide +kernel
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c535tl c535tr (by decide +kernel) c535tl_closed c535tr_closed
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 547413397
noncomputable def c536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80030008ccd3f34c3e0c33cf0ffc033000c3c30fcc00f1
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c536t⟩
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  decide +kernel
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 547893397
noncomputable def c537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30330f8fcd0008f3e03c7ff00c33f3000c3c30f3c0ccd
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c537t⟩
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  decide +kernel
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 548213397
noncomputable def c538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e000c0023334fcd30fbff00c33f3000c3c30f3c00f1
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c538t⟩
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  decide +kernel
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 548373397
noncomputable def c539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c430c00c7cf000c3c30fcc3ff0
noncomputable def c539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3e3cf8c023334fcd0008f02
noncomputable def c539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c539tl c539tr
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c539t⟩
theorem c539tl_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tl.values = true := by
  decide +kernel
theorem c539tr_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tr.values = true := by
  decide +kernel
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c539tl c539tr (by decide +kernel) c539tl_closed c539tr_closed
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 548533397
noncomputable def c540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e000c0023334fcd30fbff00c33f3000c3c30f3c00f1
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c540t⟩
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  decide +kernel
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 548693397
noncomputable def c541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e000c0023334fcd30fbff00c33f3000c3c30f3c00f1
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c541t⟩
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  decide +kernel
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 549013397
noncomputable def c542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f30f3c033000c0c30f0c0f30
noncomputable def c542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3e3cf8fcd03c40cd3334032
noncomputable def c542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c542tl c542tr
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c542t⟩
theorem c542tl_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tl.values = true := by
  decide +kernel
theorem c542tr_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tr.values = true := by
  decide +kernel
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c542tl c542tr (by decide +kernel) c542tl_closed c542tr_closed
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 549493397
noncomputable def c543tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7cf0ffc030c0cc0f3000c0c30f0c3f30
noncomputable def c543tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf033cf8003300c03e3334fcd00c8c3e
noncomputable def c543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c543tl c543tr
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c543t⟩
theorem c543tl_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tl.values = true := by
  decide +kernel
theorem c543tr_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tr.values = true := by
  decide +kernel
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c543tl c543tr (by decide +kernel) c543tl_closed c543tr_closed
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 549973397
noncomputable def c544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e000c0323334fcd30fbff00c33f3000c3c30f3c00f1
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c544t⟩
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  decide +kernel
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 550133397
noncomputable def c545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330f8f3e03c8fcd00c83f203c7ff00c33f3000c3c30f3c0ccd
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c545t⟩
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  decide +kernel
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 550293397
noncomputable def c546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33cf80030cc8fcd00c8c3e03c7ff00c33f3000c3c30f3c0ccd
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c546t⟩
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  decide +kernel
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 611253397
noncomputable def c547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf80033334fcd30fbff00c33f3000c3c30f3c00f1
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c547t⟩
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  decide +kernel
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 739253397
noncomputable def c548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc3e3cf8ccd03c40cd3f37ff0fcc3cf00cc003030c3c303cc030c
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c548t⟩
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  decide +kernel
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 803573397
noncomputable def c549t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cc30cd3c308303e0ccc400f1000c0f03000c33c00d
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c549t⟩
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 2) c549t.values = true := by
  decide +kernel
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 803733397
noncomputable def c550tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3ae401c6c940028003b253ae4000ec95724c6318d85c9201c63617248e318d80000000ca04075c636ac801d601dab200758e36ac8000001d9850000000018001520000601724800018000016abb07172480038d8
noncomputable def c550tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x55d838301d6000e5680000ecc3833ae438d9358075c6d593a3ae401d9358eb946364d63ae40001238003daae5e1000a0001238003c6d572d3ae518c6c940038ed572d000e01d96c40758ed593a
noncomputable def c550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1011748117285) c550tl c550tr
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x118d871b00768daa3b563188e3100e36ab80018000), (unpackWindows 5 3 5 0x1d7201d6001c0028000), c550t⟩
theorem c550tl_closed : every (GhostNGram.checkLocal c550M c550S 2) c550tl.values = true := by
  decide +kernel
theorem c550tr_closed : every (GhostNGram.checkLocal c550M c550S 2) c550tr.values = true := by
  decide +kernel
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 2) c550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1011748117285) c550tl c550tr (by decide +kernel) c550tl_closed c550tr_closed
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 804373397
noncomputable def c551tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c430c30c4f31f3c3ff000c3c30fcc000c
noncomputable def c551tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc230f8f3ef00bf023c34ccd3f37cc2
noncomputable def c551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c551tl c551tr
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c551t⟩
theorem c551tl_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tl.values = true := by
  decide +kernel
theorem c551tr_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tr.values = true := by
  decide +kernel
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c551tl c551tr (by decide +kernel) c551tl_closed c551tr_closed
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 804533397
noncomputable def c552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10c30c313cc7cf000c3c30fcc3ff0
noncomputable def c552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc3e3cfbcc23f37c02fc0bfc2
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c552t⟩
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tl.values = true := by
  decide +kernel
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tr.values = true := by
  decide +kernel
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 805973397
noncomputable def c553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10c30c313cc7cf000c3c30fcc3ff0
noncomputable def c553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc3e3cfbcf23f37c32fccbff2
noncomputable def c553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c553tl c553tr
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c553t⟩
theorem c553tl_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tl.values = true := by
  decide +kernel
theorem c553tr_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tr.values = true := by
  decide +kernel
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c553tl c553tr (by decide +kernel) c553tl_closed c553tr_closed
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 867573397
noncomputable def c554tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc334c0f1f03c430cd30c33c30c000c0f03000c3000f1
noncomputable def c554tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc330f0cf3c333f0cf303e3cc0bf3020c0f80c33
noncomputable def c554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13058) c554tl c554tr
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c554t⟩
theorem c554tl_closed : every (GhostNGram.checkLocal c554M c554S 2) c554tl.values = true := by
  decide +kernel
theorem c554tr_closed : every (GhostNGram.checkLocal c554M c554S 2) c554tr.values = true := by
  decide +kernel
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 2) c554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13058) c554tl c554tr (by decide +kernel) c554tl_closed c554tr_closed
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 867893397
noncomputable def c555tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc0830cdcc334330230c33c30c000c0f03000c3000f1
noncomputable def c555tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0f33f0cffc33303cc3c330c0fb303e030cf3c33
noncomputable def c555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258818) c555tl c555tr
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c555t⟩
theorem c555tl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tl.values = true := by
  decide +kernel
theorem c555tr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tr.values = true := by
  decide +kernel
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 2) c555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258818) c555tl c555tr (by decide +kernel) c555tl_closed c555tr_closed
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 868213397
noncomputable def c556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3330f8f3e3008ccd3f34f020c33ff00033f3000c3c30f3c00f1
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c556t⟩
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  decide +kernel
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 868373397
noncomputable def c557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3330f8f3e3008ccd3f34f0203c7ff00c33f3000c3c30f3c000d
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c557t⟩
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  decide +kernel
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 868533397
noncomputable def c558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfcc3cf0ffc033000c0c30f0c0f30
noncomputable def c558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3300f8c3e3cf8c020334ccd3f34f02
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c558t⟩
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tl.values = true := by
  decide +kernel
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tr.values = true := by
  decide +kernel
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 869013397
noncomputable def c559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80333cc8fcd30c8c3e03c7ff00c33f3000c3c30f3c0ccd
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c559t⟩
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  decide +kernel
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 869813397
noncomputable def c560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10c300cc0f33cf000c3c30fcc3ff0
noncomputable def c560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33330f8f3e00cccf23f34c323cc8ff2
noncomputable def c560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c560tl c560tr
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c560t⟩
theorem c560tl_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tl.values = true := by
  decide +kernel
theorem c560tr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tr.values = true := by
  decide +kernel
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c560tl c560tr (by decide +kernel) c560tl_closed c560tr_closed
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 869973397
noncomputable def c561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc3e3cf8c323334fcd3cc80f1ffc030cfcc0030f0c0330f3c00cd
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c561t⟩
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  decide +kernel
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 10019253397
noncomputable def c562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccff33c0c0c33f0c03c3cf000c3c30fcc3ff0
noncomputable def c562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3ccfe3ff80333f34c3e0fc400d3334f3e
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c562t⟩
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tl.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tr.values = true := by
  decide +kernel
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 11299253397
noncomputable def c563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cf333c0cf3c3ff00c30f30fcc3c3000c0c300cc00f0
noncomputable def c563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3cffe3cf8cfe00ccfcd00f80cd03c43f13334c3e
noncomputable def c563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c563tl c563tr
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c563t⟩
theorem c563tl_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tl.values = true := by
  decide +kernel
theorem c563tr_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tr.values = true := by
  decide +kernel
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c563tl c563tr (by decide +kernel) c563tl_closed c563tr_closed
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 1123253397
noncomputable def c564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf80333334fcd30fbff00c33f3000c3c30f3c00f1
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c564t⟩
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  decide +kernel
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 1187413397
noncomputable def c565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80330308ccd3f34c3e0c33ff00033f3000c3c30f3c00f1
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c565t⟩
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 1) c565t.values = true := by
  decide +kernel
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 1187573397
noncomputable def c566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3330f8f3e3f3430d33340c203c7ff00c33f3000c3c30f3c000d
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c566t⟩
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  decide +kernel
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
