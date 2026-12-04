import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c458M : Machine 4 := unpackMachine4 716643237
noncomputable def c458tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333cc3cf33c0ccfcc30c0cc0cf30330cccc33c0f0000c0c0f0c0030f30c
noncomputable def c458tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcb03f2c0cc8c332f0cc8f3c1fcf0433c10030700c1ccf040332
noncomputable def c458tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c458tll c458tlr
noncomputable def c458trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33ccccf33fc3bff0e033cfcf0e0fc3b0f0ef0fc80f0e33c3b3f0e
noncomputable def c458trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffcffff3f3fcc3ff3cffcc0ff3c3fccfcf30f3cf3cf3ff3cccff3
noncomputable def c458tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249075) c458trl c458trr
noncomputable def c458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c458tl c458tr
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c458t⟩
theorem c458tll_closed : every (GhostNGram.checkLocal c458M c458S 2) c458tll.values = true := by
  decide +kernel
theorem c458tlr_closed : every (GhostNGram.checkLocal c458M c458S 2) c458tlr.values = true := by
  decide +kernel
theorem c458tl_closed : every (GhostNGram.checkLocal c458M c458S 2) c458tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c458tll c458tlr (by decide +kernel) c458tll_closed c458tlr_closed
theorem c458trl_closed : every (GhostNGram.checkLocal c458M c458S 2) c458trl.values = true := by
  decide +kernel
theorem c458trr_closed : every (GhostNGram.checkLocal c458M c458S 2) c458trr.values = true := by
  decide +kernel
theorem c458tr_closed : every (GhostNGram.checkLocal c458M c458S 2) c458tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249075) c458trl c458trr (by decide +kernel) c458trl_closed c458trr_closed
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 2) c458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c458tl c458tr (by decide +kernel) c458tl_closed c458tr_closed
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 1999843237
noncomputable def c459tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3033c0ccfc000cc0300f0c3c033000c3030ccc03f0
noncomputable def c459tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3043cccf30fcc03330cccc30f0cfc30ccc
noncomputable def c459tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c459tll c459tlr
noncomputable def c459trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ecc3b3323ccbf323f07fc1f3043c1cf04332
noncomputable def c459trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f3f3033f0cf33cfcf3fc380f3c3cc3f3
noncomputable def c459tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c459trl c459trr
noncomputable def c459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c459tl c459tr
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c459t⟩
theorem c459tll_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tll.values = true := by
  decide +kernel
theorem c459tlr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tlr.values = true := by
  decide +kernel
theorem c459tl_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c459tll c459tlr (by decide +kernel) c459tll_closed c459tlr_closed
theorem c459trl_closed : every (GhostNGram.checkLocal c459M c459S 1) c459trl.values = true := by
  decide +kernel
theorem c459trr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459trr.values = true := by
  decide +kernel
theorem c459tr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c459trl c459trr (by decide +kernel) c459trl_closed c459trr_closed
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c459tl c459tr (by decide +kernel) c459tl_closed c459tr_closed
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 4559843237
noncomputable def c460tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30304330c0c33000c1303c0c00c000c30030300c0300c
noncomputable def c460tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf003cc0cf300fcc030e0cf0403320ccc80f0e
noncomputable def c460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c460tl c460tr
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 3 3 2 0x3300), c460t⟩
theorem c460tl_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tl.values = true := by
  decide +kernel
theorem c460tr_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tr.values = true := by
  decide +kernel
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 2) c460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c460tl c460tr (by decide +kernel) c460tl_closed c460tr_closed
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 5839843237
noncomputable def c461tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30304330c0c33000c1303c0c00c000c30030300c0300c
noncomputable def c461tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c0cf300fcc030f00c380f0e0cf0403320ccc800f3
noncomputable def c461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c461tl c461tr
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 3 3 2 0x3300), c461t⟩
theorem c461tl_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tl.values = true := by
  decide +kernel
theorem c461tr_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tr.values = true := by
  decide +kernel
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 2) c461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c461tl c461tr (by decide +kernel) c461tl_closed c461tr_closed
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 8399843237
noncomputable def c462tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3f572019a95d63fba000000032010000c7eaf80189bf57544c4d4c7e95726a50d8fee80013ab9287009a3f5789000120192873135000050c000000006026a500001800268000e2401898003544
noncomputable def c462tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xc758fd4f0031abc66cc00c0d8fd4f0001721d20c189bfac7aa0000321d20c00c00719b3000178b30980006ae4382000038b3098004eaf1651c4d4c7f58a4004807165100000190e08189806c7aa
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3381481453097) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x31fd63f4fd5f5788071eb1e363dfd6006cd5c801900018000), (unpackWindows 5 3 5 0x18062789a80048000), c462t⟩
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tl.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tr.values = true := by
  decide +kernel
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 2) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3381481453097) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 9679843237
noncomputable def c463tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x4ca51145144c132940000d1304ca5000d144c132940d145130009500003444000090031141c0000000000c01328a00000300713280000283000093de5941c
noncomputable def c463tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x93de5946400950c3de456006d430f7915871b50c3de4560071330f78a4471328344c50f1c4ca4513143c01c4c00032911c71330f78a44
noncomputable def c463tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 497846842496060) c463tlll c463tllr
noncomputable def c463tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x71c4cc3e130a400000000c40171328000330a4071330f84c2971329130f85e1c7130cc3ca8401c6cf7965191c71b3de5946471328330f85e1c71344c3ca84
noncomputable def c463tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1c30f7967101c6cf7913145c71b3de44c5100000c3de59c400093de44c517132800d13145c4ca0d144c517132914513144001b3de44c51
noncomputable def c463tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 38658133073) c463tlrl c463tlrr
noncomputable def c463tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 117002572900) c463tll c463tlr
noncomputable def c463trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1c4d144c3ca9c71300330f2a01c4c344c3ca9c7130d130f2a00000344c7098000079131c2671c70c3de59c400000031070200000f7961c08071300330f2a
noncomputable def c463trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1c3de5997201c71e44c71b9c71c79131c6e00000f79665c8000079131c6e00070f84c7138071c3e131c4e71c70f84c7138001c79131c6e
noncomputable def c463trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 500360553893674) c463trll c463trlr
noncomputable def c463trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x71c70c3e14ccc071c3de4533371c70f7914ccc071c30f8533300001e599240c001c0034533371c70f79665c800000c41c90300001e587240c001c3de45333
noncomputable def c463trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1c71c79665b7300001e5996dcc001c79665b7301c71e5996dcc071c44c3de4f01c70330f793dc71c0cc3de4f00071130f793dc71c44c3de4f
noncomputable def c463trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 120473247311) c463trrl c463trrr
noncomputable def c463tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 7817878935922) c463trl c463trr
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 7817662010993) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 6 0xc3e130f78f7963de4514510d14400d144c3c330f45130344c0033000c40000c0000), (unpackWindows 11 3 6 0x1c71c01c70001c71c6c071b0006dc71301c4dc4ca000240000), c463t⟩
theorem c463tlll_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tlll.values = true := by
  decide +kernel
theorem c463tllr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tllr.values = true := by
  decide +kernel
theorem c463tll_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 497846842496060) c463tlll c463tllr (by decide +kernel) c463tlll_closed c463tllr_closed
theorem c463tlrl_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tlrl.values = true := by
  decide +kernel
theorem c463tlrr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tlrr.values = true := by
  decide +kernel
theorem c463tlr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 38658133073) c463tlrl c463tlrr (by decide +kernel) c463tlrl_closed c463tlrr_closed
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 117002572900) c463tll c463tlr (by decide +kernel) c463tll_closed c463tlr_closed
theorem c463trll_closed : every (GhostNGram.checkLocal c463M c463S 2) c463trll.values = true := by
  decide +kernel
theorem c463trlr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463trlr.values = true := by
  decide +kernel
theorem c463trl_closed : every (GhostNGram.checkLocal c463M c463S 2) c463trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 500360553893674) c463trll c463trlr (by decide +kernel) c463trll_closed c463trlr_closed
theorem c463trrl_closed : every (GhostNGram.checkLocal c463M c463S 2) c463trrl.values = true := by
  decide +kernel
theorem c463trrr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463trrr.values = true := by
  decide +kernel
theorem c463trr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 120473247311) c463trrl c463trrr (by decide +kernel) c463trrl_closed c463trrr_closed
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 7817878935922) c463trl c463trr (by decide +kernel) c463trl_closed c463trr_closed
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 2) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 7817662010993) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 10959843237
noncomputable def c464tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3033c0ccfc000cc0300f0c3c033000c3030ccc03f0
noncomputable def c464tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3043cccf30fcc03330cccc30f0cfc30ccc
noncomputable def c464tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c464tll c464tlr
noncomputable def c464trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ecc3b3323ccbf323f07fc1f3043c1cf04332
noncomputable def c464trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f3f3033f0cf33cfcf3fc380f3c3cc3f3
noncomputable def c464tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c464trl c464trr
noncomputable def c464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c464tl c464tr
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c464t⟩
theorem c464tll_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tll.values = true := by
  decide +kernel
theorem c464tlr_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tlr.values = true := by
  decide +kernel
theorem c464tl_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c464tll c464tlr (by decide +kernel) c464tll_closed c464tlr_closed
theorem c464trl_closed : every (GhostNGram.checkLocal c464M c464S 1) c464trl.values = true := by
  decide +kernel
theorem c464trr_closed : every (GhostNGram.checkLocal c464M c464S 1) c464trr.values = true := by
  decide +kernel
theorem c464tr_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c464trl c464trr (by decide +kernel) c464trl_closed c464trr_closed
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c464tl c464tr (by decide +kernel) c464tl_closed c464tr_closed
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 14799843237
noncomputable def c465tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3033c0ccfc000cc0300f0c3c033000c3030ccc03f0
noncomputable def c465tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3043cccf30fcc03330cccc30f0cfc30ccc
noncomputable def c465tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c465tll c465tlr
noncomputable def c465trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ecc3b3323ccbf323f07fc1f3043c1cf04332
noncomputable def c465trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff3f303ff0ff33cfcf3fc380f3c3cc3f3
noncomputable def c465tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c465trl c465trr
noncomputable def c465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c465tl c465tr
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c465t⟩
theorem c465tll_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tll.values = true := by
  decide +kernel
theorem c465tlr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tlr.values = true := by
  decide +kernel
theorem c465tl_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c465tll c465tlr (by decide +kernel) c465tll_closed c465tlr_closed
theorem c465trl_closed : every (GhostNGram.checkLocal c465M c465S 1) c465trl.values = true := by
  decide +kernel
theorem c465trr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465trr.values = true := by
  decide +kernel
theorem c465tr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c465trl c465trr (by decide +kernel) c465trl_closed c465trr_closed
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c465tl c465tr (by decide +kernel) c465tl_closed c465tr_closed
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 17359843237
noncomputable def c466tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc3030cccc030330cccc33c0f030030c030000c30030303c0300c
noncomputable def c466tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cc833323cf040332c0ccb30c10cf04c0c10030700c10c30733c1
noncomputable def c466tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209100) c466tll c466tlr
noncomputable def c466trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf00f333c383f0ecfc3b330e03c38c30e00c3b030e0cc3b0f0e
noncomputable def c466trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cff333ff03f330fcc0cff0f3cf3cf3033cf0cf3333cc03f3
noncomputable def c466tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c466trl c466trr
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c466t⟩
theorem c466tll_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tll.values = true := by
  decide +kernel
theorem c466tlr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tlr.values = true := by
  decide +kernel
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209100) c466tll c466tlr (by decide +kernel) c466tll_closed c466tlr_closed
theorem c466trl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trl.values = true := by
  decide +kernel
theorem c466trr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trr.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c466trl c466trr (by decide +kernel) c466trl_closed c466trr_closed
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 2) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 18639843237
noncomputable def c467tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc030c00c0c033300cf00c0c0f0000c30030300c3c0f0
noncomputable def c467tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0c10030700c13030430ccccc30f30cfcc3330cc
noncomputable def c467tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c467tlll c467tllr
noncomputable def c467tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ccbf3c100ccb03320cf0733c1cc304f0c1fc304f3c1
noncomputable def c467tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330ec0c38c30ef0c3bf3320cccb33323ccc8030e
noncomputable def c467tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246578) c467tlrl c467tlrr
noncomputable def c467tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c467tll c467tlr
noncomputable def c467trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc383f0ecfc38ff0ec3c38cf0e3cc3bf30e03c3bcf0e
noncomputable def c467trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf3033cf0cf3333ccf0f3c03ccc0f3f03cff0f3
noncomputable def c467trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c467trll c467trlr
noncomputable def c467trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333f30fcfc3f30ccfc03f3cf3ccfcf3ff3cf03f3
noncomputable def c467trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcff0f3ff3cff3f3fcccfffccfc0cffc33ffccff
noncomputable def c467trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62271) c467trrl c467trrr
noncomputable def c467tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15603) c467trl c467trr
noncomputable def c467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c467tl c467tr
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c467t⟩
theorem c467tlll_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tlll.values = true := by
  decide +kernel
theorem c467tllr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tllr.values = true := by
  decide +kernel
theorem c467tll_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c467tlll c467tllr (by decide +kernel) c467tlll_closed c467tllr_closed
theorem c467tlrl_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tlrl.values = true := by
  decide +kernel
theorem c467tlrr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tlrr.values = true := by
  decide +kernel
theorem c467tlr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246578) c467tlrl c467tlrr (by decide +kernel) c467tlrl_closed c467tlrr_closed
theorem c467tl_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c467tll c467tlr (by decide +kernel) c467tll_closed c467tlr_closed
theorem c467trll_closed : every (GhostNGram.checkLocal c467M c467S 2) c467trll.values = true := by
  decide +kernel
theorem c467trlr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467trlr.values = true := by
  decide +kernel
theorem c467trl_closed : every (GhostNGram.checkLocal c467M c467S 2) c467trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c467trll c467trlr (by decide +kernel) c467trll_closed c467trlr_closed
theorem c467trrl_closed : every (GhostNGram.checkLocal c467M c467S 2) c467trrl.values = true := by
  decide +kernel
theorem c467trrr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467trrr.values = true := by
  decide +kernel
theorem c467trr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62271) c467trrl c467trrr (by decide +kernel) c467trrl_closed c467trrr_closed
theorem c467tr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15603) c467trl c467trr (by decide +kernel) c467trl_closed c467trr_closed
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 2) c467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c467tl c467tr (by decide +kernel) c467tl_closed c467tr_closed
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 22479843237
noncomputable def c468tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc303f0c33c0ccf0f33c0c0f0f03c000f0000c30030c03c00cf0
noncomputable def c468tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3030c30c33000c30030030c33fc3cff0f0fc00ff0c3fc0000c
noncomputable def c468tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50160) c468tlll c468tllr
noncomputable def c468tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300cc303333f0c3fc3000ccc3c30cf0cccc30f30c03c303f0c
noncomputable def c468tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ccccf3003ccc0f30c3cc333303ccccc3300cccc33333ccc
noncomputable def c468tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c468tlrl c468tlrr
noncomputable def c468tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c468tll c468tlr
noncomputable def c468trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0733c100f0703c130f0400c1c03043fccc3f30cfcccff30c0c1
noncomputable def c468trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3332cccc80332c0cc8c3320ff073fc103f070fc133f04ffc1
noncomputable def c468trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62401) c468trll c468trlr
noncomputable def c468trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf3c33cccf0e0fc3b3f0ecfcc80f0ec3cc8cf320fccb0f0e
noncomputable def c468trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cff333ff0ff333fcc0cffc0fccc3f30f3cf3cf300fcc0ff3
noncomputable def c468trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52467) c468trrl c468trrr
noncomputable def c468tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c468trl c468trr
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4044) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 6 3 2 0x3f30ccc00), c468t⟩
theorem c468tlll_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tlll.values = true := by
  decide +kernel
theorem c468tllr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tllr.values = true := by
  decide +kernel
theorem c468tll_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50160) c468tlll c468tllr (by decide +kernel) c468tlll_closed c468tllr_closed
theorem c468tlrl_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tlrl.values = true := by
  decide +kernel
theorem c468tlrr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tlrr.values = true := by
  decide +kernel
theorem c468tlr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c468tlrl c468tlrr (by decide +kernel) c468tlrl_closed c468tlrr_closed
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c468tll c468tlr (by decide +kernel) c468tll_closed c468tlr_closed
theorem c468trll_closed : every (GhostNGram.checkLocal c468M c468S 2) c468trll.values = true := by
  decide +kernel
theorem c468trlr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468trlr.values = true := by
  decide +kernel
theorem c468trl_closed : every (GhostNGram.checkLocal c468M c468S 2) c468trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62401) c468trll c468trlr (by decide +kernel) c468trll_closed c468trlr_closed
theorem c468trrl_closed : every (GhostNGram.checkLocal c468M c468S 2) c468trrl.values = true := by
  decide +kernel
theorem c468trrr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468trrr.values = true := by
  decide +kernel
theorem c468trr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52467) c468trrl c468trrr (by decide +kernel) c468trrl_closed c468trrr_closed
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c468trl c468trr (by decide +kernel) c468trl_closed c468trr_closed
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 2) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4044) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 23759843237
noncomputable def c469tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3330c3c33c0cc030c0c0c333f0c3c03f0ccc0030c0c033003c000c
noncomputable def c469tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc1cf04fc1f3070c133043c1ff333cc3f33cccc330ccc0f300c1
noncomputable def c469tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c469tll c469tlr
noncomputable def c469trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcecf38fcefc3b30e3c383ceffcb3f23fcbf32ccc8f320fc830e
noncomputable def c469trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3ffffcf3f33fcfcf3c3cccf30fcc0ff
noncomputable def c469tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c469trl c469trr
noncomputable def c469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c469tl c469tr
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c469t⟩
theorem c469tll_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tll.values = true := by
  decide +kernel
theorem c469tlr_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tlr.values = true := by
  decide +kernel
theorem c469tl_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c469tll c469tlr (by decide +kernel) c469tll_closed c469tlr_closed
theorem c469trl_closed : every (GhostNGram.checkLocal c469M c469S 1) c469trl.values = true := by
  decide +kernel
theorem c469trr_closed : every (GhostNGram.checkLocal c469M c469S 1) c469trr.values = true := by
  decide +kernel
theorem c469tr_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c469trl c469trr (by decide +kernel) c469trl_closed c469trr_closed
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c469tl c469tr (by decide +kernel) c469tl_closed c469tr_closed
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 25039843237
noncomputable def c470tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3330c303000cc033c0c0fc00f0c3c033000c3030ccc33f0
noncomputable def c470tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc1f3040c13f33fccc307ccc0f330ccfc300cc33333cc
noncomputable def c470tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c470tll c470tlr
noncomputable def c470trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3c3ccf0e0c3b30efc3b3323ccbfc1cf04fc10ccbf32
noncomputable def c470trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfffff303ff3f3f3cc3f33fcf0ff
noncomputable def c470tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c470trl c470trr
noncomputable def c470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c470tl c470tr
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c470t⟩
theorem c470tll_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tll.values = true := by
  decide +kernel
theorem c470tlr_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tlr.values = true := by
  decide +kernel
theorem c470tl_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c470tll c470tlr (by decide +kernel) c470tll_closed c470tlr_closed
theorem c470trl_closed : every (GhostNGram.checkLocal c470M c470S 1) c470trl.values = true := by
  decide +kernel
theorem c470trr_closed : every (GhostNGram.checkLocal c470M c470S 1) c470trr.values = true := by
  decide +kernel
theorem c470tr_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c470trl c470trr (by decide +kernel) c470trl_closed c470trr_closed
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c470tl c470tr (by decide +kernel) c470tl_closed c470tr_closed
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 726243237
noncomputable def c471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30e03ccfc10304cc10ccb3f0303333000c3030c3c0f0c
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c471t⟩
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  decide +kernel
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 729443237
noncomputable def c472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf30cc830e3f040c133040323c333f0303333000c3030c3c0001
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c472t⟩
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  decide +kernel
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 732643237
noncomputable def c473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc380f300c8cc13f043323c333f0303333000c3030c3c00c1
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c473t⟩
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  decide +kernel
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 735851237
noncomputable def c474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f000300f0c3c03f00cc333000c303030c0f30
noncomputable def c474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc0cd0cc830e33043c10c30f0c0304fc1
noncomputable def c474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c474tl c474tr
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c474t⟩
theorem c474tl_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tl.values = true := by
  decide +kernel
theorem c474tr_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tr.values = true := by
  decide +kernel
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c474tl c474tr (by decide +kernel) c474tl_closed c474tr_closed
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 735859237
noncomputable def c475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x10c073f03030f0cccc0f3000c303030c30f0
noncomputable def c475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc0320cc830e003430d33043c13f040cd
noncomputable def c475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c475tl c475tr
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c475t⟩
theorem c475tl_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tl.values = true := by
  decide +kernel
theorem c475tr_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tr.values = true := by
  decide +kernel
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c475tl c475tr (by decide +kernel) c475tl_closed c475tr_closed
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 735867237
noncomputable def c476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cc3c33f0303333000c303030c0f30
noncomputable def c476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc30e00cc3323304fc1033400e
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c476t⟩
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tl.values = true := by
  decide +kernel
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tr.values = true := by
  decide +kernel
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 735891237
noncomputable def c477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0c3cc30f0cfc033000c303030c3330
noncomputable def c477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc30e00cc0cd0304cc13f04332
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c477t⟩
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tl.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tr.values = true := by
  decide +kernel
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 735899237
noncomputable def c478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cc3c33f0303333000c303030c0f30
noncomputable def c478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30cc830e00cc0cd0304cc13f04032
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c478t⟩
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tl.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tr.values = true := by
  decide +kernel
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 735907237
noncomputable def c479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30330f0cfc333000c303030c0f30
noncomputable def c479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc30e00cc0cd0304cc13f04332
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c479t⟩
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tl.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tr.values = true := by
  decide +kernel
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 735915237
noncomputable def c480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3030cf0cfc0ff0ccc0f3000c303030c30f0
noncomputable def c480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc30e00cc33303343cd0304cc13f04332
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c480t⟩
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tl.values = true := by
  decide +kernel
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tr.values = true := by
  decide +kernel
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 735931237
noncomputable def c481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30330f0cfc333000c303030c0f30
noncomputable def c481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc30e00cc0fd0304cc13f04332
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c481t⟩
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tl.values = true := by
  decide +kernel
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tr.values = true := by
  decide +kernel
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 735971237
noncomputable def c482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0cc3c03f0cfc333000c303030c0f30
noncomputable def c482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30cc830e00ccfc10304cc10f040fd
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c482t⟩
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tl.values = true := by
  decide +kernel
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tr.values = true := by
  decide +kernel
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 735979237
noncomputable def c483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cc3c33f0303333000c303030c0f30
noncomputable def c483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc30e00cc0fd33043c13f04332
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c483t⟩
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tl.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tr.values = true := by
  decide +kernel
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 742251237
noncomputable def c484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c0c0fc33f03fc00f0c3c033000c3030ccc0cf0
noncomputable def c484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e03ccfc10f343320304cc13c300cc0f303c1
noncomputable def c484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c484tl c484tr
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c484t⟩
theorem c484tl_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tl.values = true := by
  decide +kernel
theorem c484tr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tr.values = true := by
  decide +kernel
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c484tl c484tr (by decide +kernel) c484tl_closed c484tr_closed
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 742259237
noncomputable def c485tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x10c04ff03030f0cc3c0cf000c3030ccc33f0
noncomputable def c485tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e03cc3cd00c8332003430d33043c13f040cd
noncomputable def c485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c485tl c485tr
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c485t⟩
theorem c485tl_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tl.values = true := by
  decide +kernel
theorem c485tr_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tr.values = true := by
  decide +kernel
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c485tl c485tr (by decide +kernel) c485tl_closed c485tr_closed
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 742291237
noncomputable def c486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0cf0cfc333000c30300cc30f0
noncomputable def c486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3320cf8fc13c300c133043cd
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c486t⟩
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tl.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tr.values = true := by
  decide +kernel
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 742299237
noncomputable def c487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0ccfc0ff030330f000c3030ccc0cf0
noncomputable def c487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3320cf83cd0304cc13f04032
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c487t⟩
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tl.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tr.values = true := by
  decide +kernel
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 742307237
noncomputable def c488t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc3320cf8fc10304cc10f34c0ccfc0ff0c3c0030c0c333033c0f0c
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c488t⟩
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  decide +kernel
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 742315237
noncomputable def c489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30333f03fc30f000c3030ccc0cf0
noncomputable def c489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc33e0ccc3cd0304cc13f04332
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c489t⟩
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tl.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tr.values = true := by
  decide +kernel
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 742331237
noncomputable def c490tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f30c30333330cc0030330c3cc3333f03cfc3c0f0000c0c0f00cfc3f3f0
noncomputable def c490tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff70ffdccf04f3c1fcf0400c1c0304f3cc0cf3333ccfcf3033c1
noncomputable def c490tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245964) c490tll c490tlr
noncomputable def c490trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cf8cf3e30ccbc33203cfbfffd00ccb3ffdf3ff43ffd3fff70332
noncomputable def c490trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3cffcf3f33cc3cf3cf3cc0cf3c33ccff3e0fcfb3f3effcf8ccf3
noncomputable def c490tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249662) c490trl c490trr
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c490t⟩
theorem c490tll_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tll.values = true := by
  decide +kernel
theorem c490tlr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tlr.values = true := by
  decide +kernel
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245964) c490tll c490tlr (by decide +kernel) c490tll_closed c490tlr_closed
theorem c490trl_closed : every (GhostNGram.checkLocal c490M c490S 2) c490trl.values = true := by
  decide +kernel
theorem c490trr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490trr.values = true := by
  decide +kernel
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249662) c490trl c490trr (by decide +kernel) c490trl_closed c490trr_closed
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 2) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 742339237
noncomputable def c491tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c30f033c333000c3030f0c3f30
noncomputable def c491tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3307f010304f0c3fc3ff03033c01
noncomputable def c491tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13296) c491tll c491tlr
noncomputable def c491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccf3efcfbc3e0cc8c3e0cf8ffdf3f43fdfcf4fc1ff07c3d33f7ffd
noncomputable def c491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c491tl c491tr
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c491t⟩
theorem c491tll_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tll.values = true := by
  decide +kernel
theorem c491tlr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tlr.values = true := by
  decide +kernel
theorem c491tl_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13296) c491tll c491tlr (by decide +kernel) c491tll_closed c491tlr_closed
theorem c491tr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tr.values = true := by
  decide +kernel
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c491tl c491tr (by decide +kernel) c491tl_closed c491tr_closed
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 742371237
noncomputable def c492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0c0fc33f03fc30f000c3030ccc0cf0
noncomputable def c492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3320cf8fc10304cc10f043fd
noncomputable def c492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c492tl c492tr
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c492t⟩
theorem c492tl_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tl.values = true := by
  decide +kernel
theorem c492tr_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tr.values = true := by
  decide +kernel
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c492tl c492tr (by decide +kernel) c492tl_closed c492tr_closed
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 742379237
noncomputable def c493tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30333f03fc30f000c3030ccc0cf0
noncomputable def c493tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3320cf8fc10304cc10f043fd
noncomputable def c493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c493tl c493tr
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c493t⟩
theorem c493tl_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tl.values = true := by
  decide +kernel
theorem c493tr_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tr.values = true := by
  decide +kernel
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c493tl c493tr (by decide +kernel) c493tl_closed c493tr_closed
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 742387237
noncomputable def c494tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb52201b2cf291b00039b0003601ce6c2d4d80739b0026c000e6400048064b1c000000006014a50000180a2940001430004ce79b1c
noncomputable def c494tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa294000d8a531b0e73a648c6c39ce99000000032014da801cd53236a007354c4c6339e6cf2318ce79b3cb514000d53009b0e73a64
noncomputable def c494tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41018694460) c494tll c494tlr
noncomputable def c494trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8da839b37180000e6cda6b51401b1ea936a0e6cdc68da839cf3b40000064382b52201cd9640000e73ced4da839cf3b40004e79382
noncomputable def c494trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8c633cbe36c004cf2f8db02633cbe36d318cf2f8db00013c9d20d36a0d8f8ab4c6d39e5f4a31b4e797d20000321d20e36a0d8f8ab
noncomputable def c494tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41689782226) c494trl c494trr
noncomputable def c494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1208432217) c494tl c494tr
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x139e4739807300d801900018000), (unpackWindows 13 3 5 0x46364c6c04da36a26d4b52318c53188131b51545280048000), c494t⟩
theorem c494tll_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tll.values = true := by
  decide +kernel
theorem c494tlr_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tlr.values = true := by
  decide +kernel
theorem c494tl_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41018694460) c494tll c494tlr (by decide +kernel) c494tll_closed c494tlr_closed
theorem c494trl_closed : every (GhostNGram.checkLocal c494M c494S 2) c494trl.values = true := by
  decide +kernel
theorem c494trr_closed : every (GhostNGram.checkLocal c494M c494S 2) c494trr.values = true := by
  decide +kernel
theorem c494tr_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41689782226) c494trl c494trr (by decide +kernel) c494trl_closed c494trr_closed
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 2) c494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1208432217) c494tl c494tr (by decide +kernel) c494tl_closed c494tr_closed
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 742395237
noncomputable def c495tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1348806cb3c8d2201b2cf000d80739b04d3601ce6c234d80739b0026c000e6400048064b1c000000006014a50000180a294000143291b00039b0
noncomputable def c495tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa294000d8a53188e73a648c6239ce99000000032018c6801cd5300048e73a648d14000d53009a007354c4c6801cd5300988e73a64
noncomputable def c495tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1324192118092) c495tll c495tlr
noncomputable def c495trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2345006c7aa026839b37180000064382000039b3699345006c7aa026839cf3b531a0e73ced4d2201cd9663488073659000039cf3b631a0e73ced
noncomputable def c495trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8c6339e634c004ce798d3026339e634d318ce798d30268363e2ad31a0d8f8ab8c6839b37180000c87483000139e520e31a0d8f8ab
noncomputable def c495tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1312664505798) c495trl c495trr
noncomputable def c495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1208432217) c495tl c495tr
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x739807300d801900018000), (unpackWindows 13 3 5 0x46344c6804d2348a6918c6298c4098c68a4d1545280048000), c495t⟩
theorem c495tll_closed : every (GhostNGram.checkLocal c495M c495S 2) c495tll.values = true := by
  decide +kernel
theorem c495tlr_closed : every (GhostNGram.checkLocal c495M c495S 2) c495tlr.values = true := by
  decide +kernel
theorem c495tl_closed : every (GhostNGram.checkLocal c495M c495S 2) c495tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1324192118092) c495tll c495tlr (by decide +kernel) c495tll_closed c495tlr_closed
theorem c495trl_closed : every (GhostNGram.checkLocal c495M c495S 2) c495trl.values = true := by
  decide +kernel
theorem c495trr_closed : every (GhostNGram.checkLocal c495M c495S 2) c495trr.values = true := by
  decide +kernel
theorem c495tr_closed : every (GhostNGram.checkLocal c495M c495S 2) c495tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1312664505798) c495trl c495trr (by decide +kernel) c495trl_closed c495trr_closed
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 2) c495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1208432217) c495tl c495tr (by decide +kernel) c495tl_closed c495tr_closed
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 745443237
noncomputable def c496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e03ccfc10304cc10ccb3f0303333000c3030c3c0f0c
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c496t⟩
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  decide +kernel
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 8428643237
noncomputable def c497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c333f0303333000c30300cc30f0
noncomputable def c497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c33e03cccf23304fc10cc8ff2
noncomputable def c497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c497tl c497tr
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c497t⟩
theorem c497tl_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tl.values = true := by
  decide +kernel
theorem c497tr_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tr.values = true := by
  decide +kernel
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c497tl c497tr (by decide +kernel) c497tl_closed c497tr_closed
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 9708643237
noncomputable def c498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13030f0c0c070f000c3030ccc33f0
noncomputable def c498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c33e03cccf23f040320cc8ff2
noncomputable def c498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c498tl c498tr
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c498t⟩
theorem c498tl_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tl.values = true := by
  decide +kernel
theorem c498tr_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tr.values = true := by
  decide +kernel
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c498tl c498tr (by decide +kernel) c498tl_closed c498tr_closed
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 21228643237
noncomputable def c499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1cfc0c0c3c330f000c3030ccc03f0
noncomputable def c499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33e03cccf20f04fc10cc8ff2
noncomputable def c499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c499tl c499tr
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c499t⟩
theorem c499tl_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tl.values = true := by
  decide +kernel
theorem c499tr_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tr.values = true := by
  decide +kernel
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c499tl c499tr (by decide +kernel) c499tl_closed c499tr_closed
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 22508643237
noncomputable def c500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304c0c3c330f000c3030ccc33f0
noncomputable def c500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33e03cccf20f04fc10cc8ff2
noncomputable def c500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c500tl c500tr
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c500t⟩
theorem c500tl_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tl.values = true := by
  decide +kernel
theorem c500tr_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tr.values = true := by
  decide +kernel
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c500tl c500tr (by decide +kernel) c500tl_closed c500tr_closed
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 2031843237
noncomputable def c501tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3033c0ccfc000cc0300f0c3c033000c3030ccc03f0
noncomputable def c501tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3043cccf33fcc03330cccc30f0cfc33ccc
noncomputable def c501tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c501tll c501tlr
noncomputable def c501trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33eccfb3323ccbf323f07fc1f3043c1cf04332
noncomputable def c501trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fff3033f0cf33cfcf3fcf80f3c3ccff3
noncomputable def c501tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c501trl c501trr
noncomputable def c501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c501tl c501tr
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c501t⟩
theorem c501tll_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tll.values = true := by
  decide +kernel
theorem c501tlr_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tlr.values = true := by
  decide +kernel
theorem c501tl_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c501tll c501tlr (by decide +kernel) c501tll_closed c501tlr_closed
theorem c501trl_closed : every (GhostNGram.checkLocal c501M c501S 1) c501trl.values = true := by
  decide +kernel
theorem c501trr_closed : every (GhostNGram.checkLocal c501M c501S 1) c501trr.values = true := by
  decide +kernel
theorem c501tr_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c501trl c501trr (by decide +kernel) c501trl_closed c501trr_closed
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c501tl c501tr (by decide +kernel) c501tl_closed c501tr_closed
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 4591843237
noncomputable def c502tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cf0030f00cfc030c0f0000c30030f00c3c0f0
noncomputable def c502tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf030700c130307f0cc3cc33f30c3c33000c1
noncomputable def c502tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c502tlll c502tllr
noncomputable def c502tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cc80332c0cc8f3c1fc30433c1ccf07f3c1
noncomputable def c502tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cfb033e30cfbf3320cccb33323ccc8033e
noncomputable def c502tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246578) c502tlrl c502tlrr
noncomputable def c502tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c502tll c502tlr
noncomputable def c502trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf8cf3ef3cf80f3ecccf8f33efccfb0f3e
noncomputable def c502trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33cff0f3033cf30f33fcfbff3e0c3ccf0f3
noncomputable def c502trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212798) c502trll c502trlr
noncomputable def c502trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfcc33f3ccfccfcf3f33cc3cf3cf3cffcf3
noncomputable def c502trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff33f3ccf3f33fcccf0333f0ccf3333c3ccf
noncomputable def c502trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259059) c502trrl c502trrr
noncomputable def c502tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52467) c502trl c502trr
noncomputable def c502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c502tl c502tr
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c502t⟩
theorem c502tlll_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tlll.values = true := by
  decide +kernel
theorem c502tllr_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tllr.values = true := by
  decide +kernel
theorem c502tll_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c502tlll c502tllr (by decide +kernel) c502tlll_closed c502tllr_closed
theorem c502tlrl_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tlrl.values = true := by
  decide +kernel
theorem c502tlrr_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tlrr.values = true := by
  decide +kernel
theorem c502tlr_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246578) c502tlrl c502tlrr (by decide +kernel) c502tlrl_closed c502tlrr_closed
theorem c502tl_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c502tll c502tlr (by decide +kernel) c502tll_closed c502tlr_closed
theorem c502trll_closed : every (GhostNGram.checkLocal c502M c502S 2) c502trll.values = true := by
  decide +kernel
theorem c502trlr_closed : every (GhostNGram.checkLocal c502M c502S 2) c502trlr.values = true := by
  decide +kernel
theorem c502trl_closed : every (GhostNGram.checkLocal c502M c502S 2) c502trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212798) c502trll c502trlr (by decide +kernel) c502trll_closed c502trlr_closed
theorem c502trrl_closed : every (GhostNGram.checkLocal c502M c502S 2) c502trrl.values = true := by
  decide +kernel
theorem c502trrr_closed : every (GhostNGram.checkLocal c502M c502S 2) c502trrr.values = true := by
  decide +kernel
theorem c502trr_closed : every (GhostNGram.checkLocal c502M c502S 2) c502trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259059) c502trrl c502trrr (by decide +kernel) c502trrl_closed c502trrr_closed
theorem c502tr_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52467) c502trl c502trr (by decide +kernel) c502trl_closed c502trr_closed
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 2) c502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c502tl c502tr (by decide +kernel) c502tl_closed c502tr_closed
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 5871843237
noncomputable def c503tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc033c00c0c030f00cf00c0c0f0000c30030300c3c0f0
noncomputable def c503tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0c10030700c130304f0ccccc30f30cfcc33f0cc
noncomputable def c503tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c503tlll c503tllr
noncomputable def c503tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ccbf3c100ccb03320cf0733c1cc304f0c1fc304f3c1
noncomputable def c503tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333ec0cf8c33ef0cfbf3320cccb33323ccc8033e
noncomputable def c503tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246578) c503tlrl c503tlrr
noncomputable def c503tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c503tll c503tlr
noncomputable def c503trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcf83f3ecfcf8ff3ec3cf8cf3e3ccfbf33e03cfbcf3e
noncomputable def c503trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf3033cf0cf3333ccf0f3c03cc30f3cc3cff0f3
noncomputable def c503trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c503trll c503trlr
noncomputable def c503trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3030f3cfcff3f300c3c33f3cf3ccfcf3ff3cf33f3
noncomputable def c503trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fccf0f33f3ccf3f33ccccff0c3c0ccfc333fcccf
noncomputable def c503trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49935) c503trrl c503trrr
noncomputable def c503tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15603) c503trl c503trr
noncomputable def c503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209726) c503tl c503tr
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c503t⟩
theorem c503tlll_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tlll.values = true := by
  decide +kernel
theorem c503tllr_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tllr.values = true := by
  decide +kernel
theorem c503tll_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c503tlll c503tllr (by decide +kernel) c503tlll_closed c503tllr_closed
theorem c503tlrl_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tlrl.values = true := by
  decide +kernel
theorem c503tlrr_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tlrr.values = true := by
  decide +kernel
theorem c503tlr_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246578) c503tlrl c503tlrr (by decide +kernel) c503tlrl_closed c503tlrr_closed
theorem c503tl_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c503tll c503tlr (by decide +kernel) c503tll_closed c503tlr_closed
theorem c503trll_closed : every (GhostNGram.checkLocal c503M c503S 2) c503trll.values = true := by
  decide +kernel
theorem c503trlr_closed : every (GhostNGram.checkLocal c503M c503S 2) c503trlr.values = true := by
  decide +kernel
theorem c503trl_closed : every (GhostNGram.checkLocal c503M c503S 2) c503trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c503trll c503trlr (by decide +kernel) c503trll_closed c503trlr_closed
theorem c503trrl_closed : every (GhostNGram.checkLocal c503M c503S 2) c503trrl.values = true := by
  decide +kernel
theorem c503trrr_closed : every (GhostNGram.checkLocal c503M c503S 2) c503trrr.values = true := by
  decide +kernel
theorem c503trr_closed : every (GhostNGram.checkLocal c503M c503S 2) c503trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49935) c503trrl c503trrr (by decide +kernel) c503trrl_closed c503trrr_closed
theorem c503tr_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15603) c503trl c503trr (by decide +kernel) c503trl_closed c503trr_closed
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 2) c503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209726) c503tl c503tr (by decide +kernel) c503tl_closed c503tr_closed
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 8431843237
noncomputable def c504tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f030fc3ccf0c33c0ccf000fc0c0f0f03c000f0000c30030c03c00cf0
noncomputable def c504tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc33330c00c33030cf0c30000cc0030cff003fc30ff0f3fc3c00c
noncomputable def c504tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246768) c504tlll c504tllr
noncomputable def c504tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c333f0cc0033300ccf03303f0ccfc330f0cfcc300f0cf3c33ff0c
noncomputable def c504tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f33cfcc3cf33f3cc03f3003ccc0f30fcccc3333ccccff333c3cc
noncomputable def c504tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3276) c504tlrl c504tlrr
noncomputable def c504tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62220) c504tll c504tlr
noncomputable def c504trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc1c3f04f3c10cf0733c1fcf0403c1c0f0700c1fff3000c1f0307c3c1
noncomputable def c504trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3ccbcf323cccbf33203cc80332c0cc8ffc10ff073fc1fff07c332
noncomputable def c504trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249793) c504trll c504trlr
noncomputable def c504trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf33ccfcf3ffcf80cf3c33cc3f3ecfcfb0f3effcc80f3ef3cf8ff3e
noncomputable def c504trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f33ffccffffcc3ccfcf33c3ff3cffccf3f30cfcf33f3fcfccfff3
noncomputable def c504trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261363) c504trrl c504trrr
noncomputable def c504tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65330) c504trl c504trr
noncomputable def c504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65484) c504tl c504tr
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 7 3 2 0x3f3f30fcc00), c504t⟩
theorem c504tlll_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tlll.values = true := by
  decide +kernel
theorem c504tllr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tllr.values = true := by
  decide +kernel
theorem c504tll_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246768) c504tlll c504tllr (by decide +kernel) c504tlll_closed c504tllr_closed
theorem c504tlrl_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tlrl.values = true := by
  decide +kernel
theorem c504tlrr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tlrr.values = true := by
  decide +kernel
theorem c504tlr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3276) c504tlrl c504tlrr (by decide +kernel) c504tlrl_closed c504tlrr_closed
theorem c504tl_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62220) c504tll c504tlr (by decide +kernel) c504tll_closed c504tlr_closed
theorem c504trll_closed : every (GhostNGram.checkLocal c504M c504S 2) c504trll.values = true := by
  decide +kernel
theorem c504trlr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504trlr.values = true := by
  decide +kernel
theorem c504trl_closed : every (GhostNGram.checkLocal c504M c504S 2) c504trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249793) c504trll c504trlr (by decide +kernel) c504trll_closed c504trlr_closed
theorem c504trrl_closed : every (GhostNGram.checkLocal c504M c504S 2) c504trrl.values = true := by
  decide +kernel
theorem c504trrr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504trrr.values = true := by
  decide +kernel
theorem c504trr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261363) c504trrl c504trrr (by decide +kernel) c504trrl_closed c504trrr_closed
theorem c504tr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65330) c504trl c504trr (by decide +kernel) c504trl_closed c504trr_closed
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 2) c504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65484) c504tl c504tr (by decide +kernel) c504tl_closed c504tr_closed
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 10991843237
noncomputable def c505tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3033c0ccfc000cc0300f0c3c033000c3030ccc03f0
noncomputable def c505tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3043cccf33fcc03330cccc30f0cfc33ccc
noncomputable def c505tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c505tll c505tlr
noncomputable def c505trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33eccfb3323ccbf323f07fc1f3043c1cf04332
noncomputable def c505trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fff3033f0cf33cfcf3fcf80f3c3ccff3
noncomputable def c505tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c505trl c505trr
noncomputable def c505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c505tl c505tr
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c505t⟩
theorem c505tll_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tll.values = true := by
  decide +kernel
theorem c505tlr_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tlr.values = true := by
  decide +kernel
theorem c505tl_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c505tll c505tlr (by decide +kernel) c505tll_closed c505tlr_closed
theorem c505trl_closed : every (GhostNGram.checkLocal c505M c505S 1) c505trl.values = true := by
  decide +kernel
theorem c505trr_closed : every (GhostNGram.checkLocal c505M c505S 1) c505trr.values = true := by
  decide +kernel
theorem c505tr_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c505trl c505trr (by decide +kernel) c505trl_closed c505trr_closed
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c505tl c505tr (by decide +kernel) c505tl_closed c505tr_closed
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 14831843237
noncomputable def c506tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3033c0ccfc000cc0300f0c3c033000c3030ccc03f0
noncomputable def c506tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3043cccf33fcc03330cccc30f0cfc33ccc
noncomputable def c506tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c506tll c506tlr
noncomputable def c506trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33eccfb3323ccbf323f07fc1f3043c1cf04332
noncomputable def c506trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffff303ff0ff33cfcf3fcf80f3c3ccff3
noncomputable def c506tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c506trl c506trr
noncomputable def c506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c506tl c506tr
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c506t⟩
theorem c506tll_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tll.values = true := by
  decide +kernel
theorem c506tlr_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tlr.values = true := by
  decide +kernel
theorem c506tl_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c506tll c506tlr (by decide +kernel) c506tll_closed c506tlr_closed
theorem c506trl_closed : every (GhostNGram.checkLocal c506M c506S 1) c506trl.values = true := by
  decide +kernel
theorem c506trr_closed : every (GhostNGram.checkLocal c506M c506S 1) c506trr.values = true := by
  decide +kernel
theorem c506tr_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c506trl c506trr (by decide +kernel) c506trl_closed c506trr_closed
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c506tl c506tr (by decide +kernel) c506tl_closed c506tr_closed
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 17391843237
noncomputable def c507tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0c10cf07c0c13c33000c13c307c00cfc033c030000c30030303c0330c
noncomputable def c507tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcffff3fc33f3fc3cc0cf30f3fff33e03cf8333e3cccbf3323ccf8f0f3
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 5 3 2 0x3f3c3f00), c507t⟩
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tl.values = true := by
  decide +kernel
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tr.values = true := by
  decide +kernel
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 2) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 18671843237
noncomputable def c508tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf0403323c30400c1f0307f0c10cc33c00cfc033c030000c30030303c0f0cc
noncomputable def c508tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3fffcfffccfc33f33ccfc3cfffc3cc0f3e3c3ccf33efccc8333efccf80cf3
noncomputable def c508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c508tl c508tr
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 5 3 2 0x3f3c3f00), c508t⟩
theorem c508tl_closed : every (GhostNGram.checkLocal c508M c508S 2) c508tl.values = true := by
  decide +kernel
theorem c508tr_closed : every (GhostNGram.checkLocal c508M c508S 2) c508tr.values = true := by
  decide +kernel
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 2) c508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c508tl c508tr (by decide +kernel) c508tl_closed c508tr_closed
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142
