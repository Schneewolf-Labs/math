import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part135
noncomputable def c3349M : Machine 4 := unpackMachine4 5966715217
noncomputable def c3349tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdffc00c1c307cf000c3c3033c0ff0
noncomputable def c3349tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8332cccbffd0ff73fd3ff4c32
noncomputable def c3349tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3349tll c3349tlr
noncomputable def c3349trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcffce333bcce3f38033
noncomputable def c3349trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cf003f00f033c3cf
noncomputable def c3349tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c3349trl c3349trr
noncomputable def c3349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3349tl c3349tr
noncomputable def c3349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3349t⟩
theorem c3349tll_closed : every (GhostNGram.checkLocal c3349M c3349S 1) c3349tll.values = true := by
  decide +kernel
theorem c3349tlr_closed : every (GhostNGram.checkLocal c3349M c3349S 1) c3349tlr.values = true := by
  decide +kernel
theorem c3349tl_closed : every (GhostNGram.checkLocal c3349M c3349S 1) c3349tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3349tll c3349tlr (by decide +kernel) c3349tll_closed c3349tlr_closed
theorem c3349trl_closed : every (GhostNGram.checkLocal c3349M c3349S 1) c3349trl.values = true := by
  decide +kernel
theorem c3349trr_closed : every (GhostNGram.checkLocal c3349M c3349S 1) c3349trr.values = true := by
  decide +kernel
theorem c3349tr_closed : every (GhostNGram.checkLocal c3349M c3349S 1) c3349tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c3349trl c3349trr (by decide +kernel) c3349trl_closed c3349trr_closed
theorem c3349t_closed : every (GhostNGram.checkLocal c3349M c3349S 1) c3349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3349tl c3349tr (by decide +kernel) c3349tl_closed c3349tr_closed
noncomputable def c3349 : VerifiedNonhalting4 := ⟨c3349M,
  GhostNGram.check_neverHalts c3349M c3349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3349t_closed)⟩
noncomputable def c3350M : Machine 4 := unpackMachine4 8526715217
noncomputable def c3350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f30fc33c3f33338fcec03c3fd03040fd33c003030c0f303fc0332
noncomputable def c3350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3350t⟩
theorem c3350t_closed : every (GhostNGram.checkLocal c3350M c3350S 1) c3350t.values = true := by
  decide +kernel
noncomputable def c3350 : VerifiedNonhalting4 := ⟨c3350M,
  GhostNGram.check_neverHalts c3350M c3350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3350t_closed)⟩
noncomputable def c3351M : Machine 4 := unpackMachine4 11086715217
noncomputable def c3351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff40c133f43fdf3c0ff000c3c3033c3ff0
noncomputable def c3351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f0cf0f3cfce0cc8f3233383f3
noncomputable def c3351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3351tl c3351tr
noncomputable def c3351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3351t⟩
theorem c3351tl_closed : every (GhostNGram.checkLocal c3351M c3351S 1) c3351tl.values = true := by
  decide +kernel
theorem c3351tr_closed : every (GhostNGram.checkLocal c3351M c3351S 1) c3351tr.values = true := by
  decide +kernel
theorem c3351t_closed : every (GhostNGram.checkLocal c3351M c3351S 1) c3351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3351tl c3351tr (by decide +kernel) c3351tl_closed c3351tr_closed
noncomputable def c3351 : VerifiedNonhalting4 := ⟨c3351M,
  GhostNGram.check_neverHalts c3351M c3351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3351t_closed)⟩
noncomputable def c3352M : Machine 4 := unpackMachine4 16206715217
noncomputable def c3352tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1ffc0c010307cf000c3c3033c0ff0
noncomputable def c3352tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3332fff4c320ccb3fd33f7cfd0ff4ffd
noncomputable def c3352tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c3352tll c3352tlr
noncomputable def c3352trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33f3bfce00ccccefcc800ec03bcce
noncomputable def c3352trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffc0ff3fcfff3c0ff0ff
noncomputable def c3352tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c3352trl c3352trr
noncomputable def c3352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3352tl c3352tr
noncomputable def c3352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3352t⟩
theorem c3352tll_closed : every (GhostNGram.checkLocal c3352M c3352S 1) c3352tll.values = true := by
  decide +kernel
theorem c3352tlr_closed : every (GhostNGram.checkLocal c3352M c3352S 1) c3352tlr.values = true := by
  decide +kernel
theorem c3352tl_closed : every (GhostNGram.checkLocal c3352M c3352S 1) c3352tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c3352tll c3352tlr (by decide +kernel) c3352tll_closed c3352tlr_closed
theorem c3352trl_closed : every (GhostNGram.checkLocal c3352M c3352S 1) c3352trl.values = true := by
  decide +kernel
theorem c3352trr_closed : every (GhostNGram.checkLocal c3352M c3352S 1) c3352trr.values = true := by
  decide +kernel
theorem c3352tr_closed : every (GhostNGram.checkLocal c3352M c3352S 1) c3352tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c3352trl c3352trr (by decide +kernel) c3352trl_closed c3352trr_closed
theorem c3352t_closed : every (GhostNGram.checkLocal c3352M c3352S 1) c3352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3352tl c3352tr (by decide +kernel) c3352tl_closed c3352tr_closed
noncomputable def c3352 : VerifiedNonhalting4 := ⟨c3352M,
  GhostNGram.check_neverHalts c3352M c3352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3352t_closed)⟩
noncomputable def c3353M : Machine 4 := unpackMachine4 17486715217
noncomputable def c3353tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307ff00307cf000c3c3033c0ff0
noncomputable def c3353tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc8c320cc8ffdf3f43fdcff7ffd
noncomputable def c3353tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3353tll c3353tlr
noncomputable def c3353trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffcec0cfccefcc8c0e3338fce
noncomputable def c3353trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fff0ff3fcfff3c0fc3ff
noncomputable def c3353tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c3353trl c3353trr
noncomputable def c3353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3353tl c3353tr
noncomputable def c3353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3353t⟩
theorem c3353tll_closed : every (GhostNGram.checkLocal c3353M c3353S 1) c3353tll.values = true := by
  decide +kernel
theorem c3353tlr_closed : every (GhostNGram.checkLocal c3353M c3353S 1) c3353tlr.values = true := by
  decide +kernel
theorem c3353tl_closed : every (GhostNGram.checkLocal c3353M c3353S 1) c3353tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3353tll c3353tlr (by decide +kernel) c3353tll_closed c3353tlr_closed
theorem c3353trl_closed : every (GhostNGram.checkLocal c3353M c3353S 1) c3353trl.values = true := by
  decide +kernel
theorem c3353trr_closed : every (GhostNGram.checkLocal c3353M c3353S 1) c3353trr.values = true := by
  decide +kernel
theorem c3353tr_closed : every (GhostNGram.checkLocal c3353M c3353S 1) c3353tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c3353trl c3353trr (by decide +kernel) c3353trl_closed c3353trr_closed
theorem c3353t_closed : every (GhostNGram.checkLocal c3353M c3353S 1) c3353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3353tl c3353tr (by decide +kernel) c3353tl_closed c3353tr_closed
noncomputable def c3353 : VerifiedNonhalting4 := ⟨c3353M,
  GhostNGram.check_neverHalts c3353M c3353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3353t_closed)⟩
noncomputable def c3354M : Machine 4 := unpackMachine4 18766715217
noncomputable def c3354tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdffc00c1c307cf000c3c3033c0ff0
noncomputable def c3354tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f320ccb3323ccbffd0ff73fd3ff7c32
noncomputable def c3354tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3354tll c3354tlr
noncomputable def c3354trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fccc33f338fceff3bc33
noncomputable def c3354trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccff30ffc3fc3ffcff
noncomputable def c3354tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c3354trl c3354trr
noncomputable def c3354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3354tl c3354tr
noncomputable def c3354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3354t⟩
theorem c3354tll_closed : every (GhostNGram.checkLocal c3354M c3354S 1) c3354tll.values = true := by
  decide +kernel
theorem c3354tlr_closed : every (GhostNGram.checkLocal c3354M c3354S 1) c3354tlr.values = true := by
  decide +kernel
theorem c3354tl_closed : every (GhostNGram.checkLocal c3354M c3354S 1) c3354tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3354tll c3354tlr (by decide +kernel) c3354tll_closed c3354tlr_closed
theorem c3354trl_closed : every (GhostNGram.checkLocal c3354M c3354S 1) c3354trl.values = true := by
  decide +kernel
theorem c3354trr_closed : every (GhostNGram.checkLocal c3354M c3354S 1) c3354trr.values = true := by
  decide +kernel
theorem c3354tr_closed : every (GhostNGram.checkLocal c3354M c3354S 1) c3354tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c3354trl c3354trr (by decide +kernel) c3354trl_closed c3354trr_closed
theorem c3354t_closed : every (GhostNGram.checkLocal c3354M c3354S 1) c3354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3354tl c3354tr (by decide +kernel) c3354tl_closed c3354tr_closed
noncomputable def c3354 : VerifiedNonhalting4 := ⟨c3354M,
  GhostNGram.check_neverHalts c3354M c3354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3354t_closed)⟩
noncomputable def c3355M : Machine 4 := unpackMachine4 21326715217
noncomputable def c3355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff3f383f3c0fc3fd0cc8ff000c0cf00304cce
noncomputable def c3355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3355t⟩
theorem c3355t_closed : every (GhostNGram.checkLocal c3355M c3355S 1) c3355t.values = true := by
  decide +kernel
noncomputable def c3355 : VerifiedNonhalting4 := ⟨c3355M,
  GhostNGram.check_neverHalts c3355M c3355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3355t_closed)⟩
noncomputable def c3356M : Machine 4 := unpackMachine4 22606715217
noncomputable def c3356tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc10f040c1c304cc1f3c0ff000c3c3033c3ff0
noncomputable def c3356tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332ccc8ffdfff4c32f3f43fd3f07fc133f73fd
noncomputable def c3356tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c3356tll c3356tlr
noncomputable def c3356trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcec0ccccef338fcecc38f0efcc8c0e0c3bf0e
noncomputable def c3356trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffff0ff0fff3ff3fcfff3c3cc3f3cfcf03f
noncomputable def c3356tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c3356trl c3356trr
noncomputable def c3356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3356tl c3356tr
noncomputable def c3356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3356t⟩
theorem c3356tll_closed : every (GhostNGram.checkLocal c3356M c3356S 1) c3356tll.values = true := by
  decide +kernel
theorem c3356tlr_closed : every (GhostNGram.checkLocal c3356M c3356S 1) c3356tlr.values = true := by
  decide +kernel
theorem c3356tl_closed : every (GhostNGram.checkLocal c3356M c3356S 1) c3356tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c3356tll c3356tlr (by decide +kernel) c3356tll_closed c3356tlr_closed
theorem c3356trl_closed : every (GhostNGram.checkLocal c3356M c3356S 1) c3356trl.values = true := by
  decide +kernel
theorem c3356trr_closed : every (GhostNGram.checkLocal c3356M c3356S 1) c3356trr.values = true := by
  decide +kernel
theorem c3356tr_closed : every (GhostNGram.checkLocal c3356M c3356S 1) c3356tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c3356trl c3356trr (by decide +kernel) c3356trl_closed c3356trr_closed
theorem c3356t_closed : every (GhostNGram.checkLocal c3356M c3356S 1) c3356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3356tl c3356tr (by decide +kernel) c3356tl_closed c3356tr_closed
noncomputable def c3356 : VerifiedNonhalting4 := ⟨c3356M,
  GhostNGram.check_neverHalts c3356M c3356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3356t_closed)⟩
noncomputable def c3357M : Machine 4 := unpackMachine4 25166715217
noncomputable def c3357tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdffc00c1c307cf000c3c3033c0ff0
noncomputable def c3357tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8332cccbffd0ff73fd3ff4c32
noncomputable def c3357tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3357tll c3357tlr
noncomputable def c3357trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c0cccf3f3ccfcef038ccef33bfce
noncomputable def c3357trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fff0ff3fcfff3c0fc3ff
noncomputable def c3357tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c3357trl c3357trr
noncomputable def c3357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3357tl c3357tr
noncomputable def c3357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3357t⟩
theorem c3357tll_closed : every (GhostNGram.checkLocal c3357M c3357S 1) c3357tll.values = true := by
  decide +kernel
theorem c3357tlr_closed : every (GhostNGram.checkLocal c3357M c3357S 1) c3357tlr.values = true := by
  decide +kernel
theorem c3357tl_closed : every (GhostNGram.checkLocal c3357M c3357S 1) c3357tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3357tll c3357tlr (by decide +kernel) c3357tll_closed c3357tlr_closed
theorem c3357trl_closed : every (GhostNGram.checkLocal c3357M c3357S 1) c3357trl.values = true := by
  decide +kernel
theorem c3357trr_closed : every (GhostNGram.checkLocal c3357M c3357S 1) c3357trr.values = true := by
  decide +kernel
theorem c3357tr_closed : every (GhostNGram.checkLocal c3357M c3357S 1) c3357tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c3357trl c3357trr (by decide +kernel) c3357trl_closed c3357trr_closed
theorem c3357t_closed : every (GhostNGram.checkLocal c3357M c3357S 1) c3357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3357tl c3357tr (by decide +kernel) c3357tl_closed c3357tr_closed
noncomputable def c3357 : VerifiedNonhalting4 := ⟨c3357M,
  GhostNGram.check_neverHalts c3357M c3357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3357t_closed)⟩
noncomputable def c3358M : Machine 4 := unpackMachine4 853115277
noncomputable def c3358tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f4c0fd0c333330c03c3000c100c30300ccc0333030000c030300c3c0330c
noncomputable def c3358tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f303fcc03f33c33833ce0cfcc03f23003800f2300c80332303c830ce
noncomputable def c3358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c3358tl c3358tr
noncomputable def c3358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c3358t⟩
theorem c3358tl_closed : every (GhostNGram.checkLocal c3358M c3358S 2) c3358tl.values = true := by
  decide +kernel
theorem c3358tr_closed : every (GhostNGram.checkLocal c3358M c3358S 2) c3358tr.values = true := by
  decide +kernel
theorem c3358t_closed : every (GhostNGram.checkLocal c3358M c3358S 2) c3358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c3358tl c3358tr (by decide +kernel) c3358tl_closed c3358tr_closed
noncomputable def c3358 : VerifiedNonhalting4 := ⟨c3358M,
  GhostNGram.check_neverHalts c3358M c3358S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3358t_closed)⟩
noncomputable def c3359M : Machine 4 := unpackMachine4 5982715217
noncomputable def c3359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33233f43fd30c8ff000c3c3033c00c1
noncomputable def c3359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf003c30f033c0f33338fce00cc3f3
noncomputable def c3359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3359tl c3359tr
noncomputable def c3359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3359t⟩
theorem c3359tl_closed : every (GhostNGram.checkLocal c3359M c3359S 1) c3359tl.values = true := by
  decide +kernel
theorem c3359tr_closed : every (GhostNGram.checkLocal c3359M c3359S 1) c3359tr.values = true := by
  decide +kernel
theorem c3359t_closed : every (GhostNGram.checkLocal c3359M c3359S 1) c3359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3359tl c3359tr (by decide +kernel) c3359tl_closed c3359tr_closed
noncomputable def c3359 : VerifiedNonhalting4 := ⟨c3359M,
  GhostNGram.check_neverHalts c3359M c3359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3359t_closed)⟩
noncomputable def c3360M : Machine 4 := unpackMachine4 16222715217
noncomputable def c3360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc133f7ff00304cc133c3cf000c3c30fcc0ff0
noncomputable def c3360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f0ffcfce00cc3f33cc830e3ff4c320cc8cce
noncomputable def c3360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3360tl c3360tr
noncomputable def c3360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3360t⟩
theorem c3360tl_closed : every (GhostNGram.checkLocal c3360M c3360S 1) c3360tl.values = true := by
  decide +kernel
theorem c3360tr_closed : every (GhostNGram.checkLocal c3360M c3360S 1) c3360tr.values = true := by
  decide +kernel
theorem c3360t_closed : every (GhostNGram.checkLocal c3360M c3360S 1) c3360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3360tl c3360tr (by decide +kernel) c3360tl_closed c3360tr_closed
noncomputable def c3360 : VerifiedNonhalting4 := ⟨c3360M,
  GhostNGram.check_neverHalts c3360M c3360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3360t_closed)⟩
noncomputable def c3361M : Machine 4 := unpackMachine4 18782715217
noncomputable def c3361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcef338fcef03bc320cc8ccef3f40c133f4cf000c3c303fc03fd
noncomputable def c3361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fcf3ffcffcfff0ffff330fc3f333cfcf33fcc33f
noncomputable def c3361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3361tl c3361tr
noncomputable def c3361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3361t⟩
theorem c3361tl_closed : every (GhostNGram.checkLocal c3361M c3361S 1) c3361tl.values = true := by
  decide +kernel
theorem c3361tr_closed : every (GhostNGram.checkLocal c3361M c3361S 1) c3361tr.values = true := by
  decide +kernel
theorem c3361t_closed : every (GhostNGram.checkLocal c3361M c3361S 1) c3361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3361tl c3361tr (by decide +kernel) c3361tl_closed c3361tr_closed
noncomputable def c3361 : VerifiedNonhalting4 := ⟨c3361M,
  GhostNGram.check_neverHalts c3361M c3361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3361t_closed)⟩
noncomputable def c3362M : Machine 4 := unpackMachine4 869115277
noncomputable def c3362t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fccf3f3fcfcff0fe00ccbc03e0cff803fd00307c0fdfc0300030cc0c030f03c333c032
noncomputable def c3362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c3362t⟩
theorem c3362t_closed : every (GhostNGram.checkLocal c3362M c3362S 2) c3362t.values = true := by
  decide +kernel
noncomputable def c3362 : VerifiedNonhalting4 := ⟨c3362M,
  GhostNGram.check_neverHalts c3362M c3362S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3362t_closed)⟩
noncomputable def c3363M : Machine 4 := unpackMachine4 869115337
noncomputable def c3363t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcccfe3ff83fdff300c10ccbf0cf030f0c003003033c0ff03033ccc
noncomputable def c3363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3363t⟩
theorem c3363t_closed : every (GhostNGram.checkLocal c3363M c3363S 1) c3363t.values = true := by
  decide +kernel
noncomputable def c3363 : VerifiedNonhalting4 := ⟨c3363M,
  GhostNGram.check_neverHalts c3363M c3363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3363t_closed)⟩
noncomputable def c3364M : Machine 4 := unpackMachine4 869115537
noncomputable def c3364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cfcf3f0ff000c0cf00fc3c3c
noncomputable def c3364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccfe3ff83fdfff00c10f04332
noncomputable def c3364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c3364tl c3364tr
noncomputable def c3364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3364t⟩
theorem c3364tl_closed : every (GhostNGram.checkLocal c3364M c3364S 1) c3364tl.values = true := by
  decide +kernel
theorem c3364tr_closed : every (GhostNGram.checkLocal c3364M c3364S 1) c3364tr.values = true := by
  decide +kernel
theorem c3364t_closed : every (GhostNGram.checkLocal c3364M c3364S 1) c3364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c3364tl c3364tr (by decide +kernel) c3364tl_closed c3364tr_closed
noncomputable def c3364 : VerifiedNonhalting4 := ⟨c3364M,
  GhostNGram.check_neverHalts c3364M c3364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3364t_closed)⟩
noncomputable def c3365M : Machine 4 := unpackMachine4 869115577
noncomputable def c3365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83f30ff433233fbcfcfff0ff000c0cf0f0f00c1
noncomputable def c3365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3365t⟩
theorem c3365t_closed : every (GhostNGram.checkLocal c3365M c3365S 1) c3365t.values = true := by
  decide +kernel
noncomputable def c3365 : VerifiedNonhalting4 := ⟨c3365M,
  GhostNGram.check_neverHalts c3365M c3365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3365t_closed)⟩
noncomputable def c3366M : Machine 4 := unpackMachine4 5992315217
noncomputable def c3366tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3dffc00c1c307cf000c3c3033c0ff0
noncomputable def c3366tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3230c8332ccc8ffdf3f43fdcff7ffd
noncomputable def c3366tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3366tll c3366tlr
noncomputable def c3366trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcfffe33fbcfe3ff8033
noncomputable def c3366trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccfc03c0cfc33fccf
noncomputable def c3366tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c3366trl c3366trr
noncomputable def c3366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3366tl c3366tr
noncomputable def c3366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3366t⟩
theorem c3366tll_closed : every (GhostNGram.checkLocal c3366M c3366S 1) c3366tll.values = true := by
  decide +kernel
theorem c3366tlr_closed : every (GhostNGram.checkLocal c3366M c3366S 1) c3366tlr.values = true := by
  decide +kernel
theorem c3366tl_closed : every (GhostNGram.checkLocal c3366M c3366S 1) c3366tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3366tll c3366tlr (by decide +kernel) c3366tll_closed c3366tlr_closed
theorem c3366trl_closed : every (GhostNGram.checkLocal c3366M c3366S 1) c3366trl.values = true := by
  decide +kernel
theorem c3366trr_closed : every (GhostNGram.checkLocal c3366M c3366S 1) c3366trr.values = true := by
  decide +kernel
theorem c3366tr_closed : every (GhostNGram.checkLocal c3366M c3366S 1) c3366tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c3366trl c3366trr (by decide +kernel) c3366trl_closed c3366trr_closed
theorem c3366t_closed : every (GhostNGram.checkLocal c3366M c3366S 1) c3366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3366tl c3366tr (by decide +kernel) c3366tl_closed c3366tr_closed
noncomputable def c3366 : VerifiedNonhalting4 := ⟨c3366M,
  GhostNGram.check_neverHalts c3366M c3366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3366t_closed)⟩
noncomputable def c3367M : Machine 4 := unpackMachine4 18792315217
noncomputable def c3367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffdf0c8cfdf3f43fd3fc00c100c3c3033c3c3d
noncomputable def c3367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3f33f8ffef0cccff
noncomputable def c3367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3367tl c3367tr
noncomputable def c3367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3367t⟩
theorem c3367tl_closed : every (GhostNGram.checkLocal c3367M c3367S 1) c3367tl.values = true := by
  decide +kernel
theorem c3367tr_closed : every (GhostNGram.checkLocal c3367M c3367S 1) c3367tr.values = true := by
  decide +kernel
theorem c3367t_closed : every (GhostNGram.checkLocal c3367M c3367S 1) c3367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3367tl c3367tr (by decide +kernel) c3367tl_closed c3367tr_closed
noncomputable def c3367 : VerifiedNonhalting4 := ⟨c3367M,
  GhostNGram.check_neverHalts c3367M c3367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3367t_closed)⟩
noncomputable def c3368M : Machine 4 := unpackMachine4 3435515217
noncomputable def c3368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff7c3233f7cfd0ff40c103f4cf000c3c303fc30fd
noncomputable def c3368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cff3ffcc3cf3ffbffef0f8cfef3f83f3
noncomputable def c3368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3368tl c3368tr
noncomputable def c3368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3368t⟩
theorem c3368tl_closed : every (GhostNGram.checkLocal c3368M c3368S 1) c3368tl.values = true := by
  decide +kernel
theorem c3368tr_closed : every (GhostNGram.checkLocal c3368M c3368S 1) c3368tr.values = true := by
  decide +kernel
theorem c3368t_closed : every (GhostNGram.checkLocal c3368M c3368S 1) c3368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3368tl c3368tr (by decide +kernel) c3368tl_closed c3368tr_closed
noncomputable def c3368 : VerifiedNonhalting4 := ⟨c3368M,
  GhostNGram.check_neverHalts c3368M c3368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3368t_closed)⟩
noncomputable def c3369M : Machine 4 := unpackMachine4 4715515217
noncomputable def c3369tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdffc00c1c307cf000c3c3033c0ff0
noncomputable def c3369tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8332cccbffd0ff73fd3ff7c32
noncomputable def c3369tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3369tll c3369tlr
noncomputable def c3369trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffef3f83fecffb0fe30fbc3e03f8cfe
noncomputable def c3369trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fff30fcf3f33fcc3cf
noncomputable def c3369tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c3369trl c3369trr
noncomputable def c3369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3369tl c3369tr
noncomputable def c3369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3369t⟩
theorem c3369tll_closed : every (GhostNGram.checkLocal c3369M c3369S 1) c3369tll.values = true := by
  decide +kernel
theorem c3369tlr_closed : every (GhostNGram.checkLocal c3369M c3369S 1) c3369tlr.values = true := by
  decide +kernel
theorem c3369tl_closed : every (GhostNGram.checkLocal c3369M c3369S 1) c3369tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3369tll c3369tlr (by decide +kernel) c3369tll_closed c3369tlr_closed
theorem c3369trl_closed : every (GhostNGram.checkLocal c3369M c3369S 1) c3369trl.values = true := by
  decide +kernel
theorem c3369trr_closed : every (GhostNGram.checkLocal c3369M c3369S 1) c3369trr.values = true := by
  decide +kernel
theorem c3369tr_closed : every (GhostNGram.checkLocal c3369M c3369S 1) c3369tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c3369trl c3369trr (by decide +kernel) c3369trl_closed c3369trr_closed
theorem c3369t_closed : every (GhostNGram.checkLocal c3369M c3369S 1) c3369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3369tl c3369tr (by decide +kernel) c3369tl_closed c3369tr_closed
noncomputable def c3369 : VerifiedNonhalting4 := ⟨c3369M,
  GhostNGram.check_neverHalts c3369M c3369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3369t_closed)⟩
noncomputable def c3370M : Machine 4 := unpackMachine4 5995515217
noncomputable def c3370tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdffc00c1c307cf000c3c3033c0ff0
noncomputable def c3370tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccbc320ccbffd0ff73fd3ff4c32
noncomputable def c3370tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3370tll c3370tlr
noncomputable def c3370trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3fff80330fcfcfefccbc3e33f8ffe
noncomputable def c3370trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cfffcc00f033c3cf
noncomputable def c3370tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c3370trl c3370trr
noncomputable def c3370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3370tl c3370tr
noncomputable def c3370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3370t⟩
theorem c3370tll_closed : every (GhostNGram.checkLocal c3370M c3370S 1) c3370tll.values = true := by
  decide +kernel
theorem c3370tlr_closed : every (GhostNGram.checkLocal c3370M c3370S 1) c3370tlr.values = true := by
  decide +kernel
theorem c3370tl_closed : every (GhostNGram.checkLocal c3370M c3370S 1) c3370tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3370tll c3370tlr (by decide +kernel) c3370tll_closed c3370tlr_closed
theorem c3370trl_closed : every (GhostNGram.checkLocal c3370M c3370S 1) c3370trl.values = true := by
  decide +kernel
theorem c3370trr_closed : every (GhostNGram.checkLocal c3370M c3370S 1) c3370trr.values = true := by
  decide +kernel
theorem c3370tr_closed : every (GhostNGram.checkLocal c3370M c3370S 1) c3370tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c3370trl c3370trr (by decide +kernel) c3370trl_closed c3370trr_closed
theorem c3370t_closed : every (GhostNGram.checkLocal c3370M c3370S 1) c3370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3370tl c3370tr (by decide +kernel) c3370tl_closed c3370tr_closed
noncomputable def c3370 : VerifiedNonhalting4 := ⟨c3370M,
  GhostNGram.check_neverHalts c3370M c3370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3370t_closed)⟩
noncomputable def c3371M : Machine 4 := unpackMachine4 16235515217
noncomputable def c3371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff7cfd0ff4ffd3fc00c100c3c3033c0cfd
noncomputable def c3371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3f30ffcffff3f8ffe0ccbc3e33fbffe
noncomputable def c3371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3371tl c3371tr
noncomputable def c3371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3371t⟩
theorem c3371tl_closed : every (GhostNGram.checkLocal c3371M c3371S 1) c3371tl.values = true := by
  decide +kernel
theorem c3371tr_closed : every (GhostNGram.checkLocal c3371M c3371S 1) c3371tr.values = true := by
  decide +kernel
theorem c3371t_closed : every (GhostNGram.checkLocal c3371M c3371S 1) c3371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3371tl c3371tr (by decide +kernel) c3371tl_closed c3371tr_closed
noncomputable def c3371 : VerifiedNonhalting4 := ⟨c3371M,
  GhostNGram.check_neverHalts c3371M c3371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3371t_closed)⟩
noncomputable def c3372M : Machine 4 := unpackMachine4 17515515217
noncomputable def c3372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f7cfd0ff4ff000c3c3033c00c1
noncomputable def c3372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fcc3ff3ffcffef0f8cfef3fbffe
noncomputable def c3372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3372tl c3372tr
noncomputable def c3372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3372t⟩
theorem c3372tl_closed : every (GhostNGram.checkLocal c3372M c3372S 1) c3372tl.values = true := by
  decide +kernel
theorem c3372tr_closed : every (GhostNGram.checkLocal c3372M c3372S 1) c3372tr.values = true := by
  decide +kernel
theorem c3372t_closed : every (GhostNGram.checkLocal c3372M c3372S 1) c3372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3372tl c3372tr (by decide +kernel) c3372tl_closed c3372tr_closed
noncomputable def c3372 : VerifiedNonhalting4 := ⟨c3372M,
  GhostNGram.check_neverHalts c3372M c3372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3372t_closed)⟩
noncomputable def c3373M : Machine 4 := unpackMachine4 18795515217
noncomputable def c3373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332f0fbcfd0ff7c323fc00c100c3c3033c0cfd
noncomputable def c3373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff0cc3f3f3f8ffefffbc3f
noncomputable def c3373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3373tl c3373tr
noncomputable def c3373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3373t⟩
theorem c3373tl_closed : every (GhostNGram.checkLocal c3373M c3373S 1) c3373tl.values = true := by
  decide +kernel
theorem c3373tr_closed : every (GhostNGram.checkLocal c3373M c3373S 1) c3373tr.values = true := by
  decide +kernel
theorem c3373t_closed : every (GhostNGram.checkLocal c3373M c3373S 1) c3373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3373tl c3373tr (by decide +kernel) c3373tl_closed c3373tr_closed
noncomputable def c3373 : VerifiedNonhalting4 := ⟨c3373M,
  GhostNGram.check_neverHalts c3373M c3373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3373t_closed)⟩
noncomputable def c3374M : Machine 4 := unpackMachine4 22635515217
noncomputable def c3374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdfff4cfdf3f43fd3fc00c100c3c3033c03c1
noncomputable def c3374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3f30ffcffff3f8ffe0ccbc3e33fbffe
noncomputable def c3374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3374tl c3374tr
noncomputable def c3374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3374t⟩
theorem c3374tl_closed : every (GhostNGram.checkLocal c3374M c3374S 1) c3374tl.values = true := by
  decide +kernel
theorem c3374tr_closed : every (GhostNGram.checkLocal c3374M c3374S 1) c3374tr.values = true := by
  decide +kernel
theorem c3374t_closed : every (GhostNGram.checkLocal c3374M c3374S 1) c3374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3374tl c3374tr (by decide +kernel) c3374tl_closed c3374tr_closed
noncomputable def c3374 : VerifiedNonhalting4 := ⟨c3374M,
  GhostNGram.check_neverHalts c3374M c3374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3374t_closed)⟩
noncomputable def c3375M : Machine 4 := unpackMachine4 23915515217
noncomputable def c3375tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03e3c3f803fdfc0c8033200304f0fd000c3f0300c3c3f0fd
noncomputable def c3375tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fffcffffffe03fcc33ff03ff83ffe0cff8f3fefcff8fffe
noncomputable def c3375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c3375tl c3375tr
noncomputable def c3375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3375t⟩
theorem c3375tl_closed : every (GhostNGram.checkLocal c3375M c3375S 2) c3375tl.values = true := by
  decide +kernel
theorem c3375tr_closed : every (GhostNGram.checkLocal c3375M c3375S 2) c3375tr.values = true := by
  decide +kernel
theorem c3375t_closed : every (GhostNGram.checkLocal c3375M c3375S 2) c3375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c3375tl c3375tr (by decide +kernel) c3375tl_closed c3375tr_closed
noncomputable def c3375 : VerifiedNonhalting4 := ⟨c3375M,
  GhostNGram.check_neverHalts c3375M c3375S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3375t_closed)⟩
noncomputable def c3376M : Machine 4 := unpackMachine4 25195515217
noncomputable def c3376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f7cfd0ff4ff000c3c3033c00c1
noncomputable def c3376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fcc3ff3ffcffef0f8cfef3fbffe
noncomputable def c3376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3376tl c3376tr
noncomputable def c3376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3376t⟩
theorem c3376tl_closed : every (GhostNGram.checkLocal c3376M c3376S 1) c3376tl.values = true := by
  decide +kernel
theorem c3376tr_closed : every (GhostNGram.checkLocal c3376M c3376S 1) c3376tr.values = true := by
  decide +kernel
theorem c3376t_closed : every (GhostNGram.checkLocal c3376M c3376S 1) c3376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3376tl c3376tr (by decide +kernel) c3376tl_closed c3376tr_closed
noncomputable def c3376 : VerifiedNonhalting4 := ⟨c3376M,
  GhostNGram.check_neverHalts c3376M c3376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3376t_closed)⟩
noncomputable def c3377M : Machine 4 := unpackMachine4 3438715217
noncomputable def c3377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc8c32f0c83fd33f7cfdcff40fd030703d3fc0030f0c0cf0c0070fd
noncomputable def c3377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcff03cff3ffcfccff3cfc3333ccffe33fbcfefff83f3
noncomputable def c3377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3377tl c3377tr
noncomputable def c3377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3377t⟩
theorem c3377tl_closed : every (GhostNGram.checkLocal c3377M c3377S 1) c3377tl.values = true := by
  decide +kernel
theorem c3377tr_closed : every (GhostNGram.checkLocal c3377M c3377S 1) c3377tr.values = true := by
  decide +kernel
theorem c3377t_closed : every (GhostNGram.checkLocal c3377M c3377S 1) c3377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3377tl c3377tr (by decide +kernel) c3377tl_closed c3377tr_closed
noncomputable def c3377 : VerifiedNonhalting4 := ⟨c3377M,
  GhostNGram.check_neverHalts c3377M c3377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3377t_closed)⟩
noncomputable def c3378M : Machine 4 := unpackMachine4 4718715217
noncomputable def c3378tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f7ff003070c133c3cf000c0c30f0c0ff0
noncomputable def c3378tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccbc320ccb3323ff7ffdf3f43fdcff7032
noncomputable def c3378tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3378tll c3378tlr
noncomputable def c3378trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc330fcf3fe3ffbffe33fbcfec0f80fec3f83fe
noncomputable def c3378trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcff03cccf3fcfff3303fccf
noncomputable def c3378tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c3378trl c3378trr
noncomputable def c3378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3378tl c3378tr
noncomputable def c3378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3378t⟩
theorem c3378tll_closed : every (GhostNGram.checkLocal c3378M c3378S 1) c3378tll.values = true := by
  decide +kernel
theorem c3378tlr_closed : every (GhostNGram.checkLocal c3378M c3378S 1) c3378tlr.values = true := by
  decide +kernel
theorem c3378tl_closed : every (GhostNGram.checkLocal c3378M c3378S 1) c3378tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3378tll c3378tlr (by decide +kernel) c3378tll_closed c3378tlr_closed
theorem c3378trl_closed : every (GhostNGram.checkLocal c3378M c3378S 1) c3378trl.values = true := by
  decide +kernel
theorem c3378trr_closed : every (GhostNGram.checkLocal c3378M c3378S 1) c3378trr.values = true := by
  decide +kernel
theorem c3378tr_closed : every (GhostNGram.checkLocal c3378M c3378S 1) c3378tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c3378trl c3378trr (by decide +kernel) c3378trl_closed c3378trr_closed
theorem c3378t_closed : every (GhostNGram.checkLocal c3378M c3378S 1) c3378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3378tl c3378tr (by decide +kernel) c3378tl_closed c3378tr_closed
noncomputable def c3378 : VerifiedNonhalting4 := ⟨c3378M,
  GhostNGram.check_neverHalts c3378M c3378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3378t_closed)⟩
noncomputable def c3379M : Machine 4 := unpackMachine4 5998715217
noncomputable def c3379tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdffc00c1c307cf000c3c3033c0ff0
noncomputable def c3379tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f320ccb3323ccbffd0ff73fd3ff4c32
noncomputable def c3379tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3379tll c3379tlr
noncomputable def c3379trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcc033f3f8ffefffb033
noncomputable def c3379trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3f0cfc03fc0f033fccf
noncomputable def c3379tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c3379trl c3379trr
noncomputable def c3379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3379tl c3379tr
noncomputable def c3379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3379t⟩
theorem c3379tll_closed : every (GhostNGram.checkLocal c3379M c3379S 1) c3379tll.values = true := by
  decide +kernel
theorem c3379tlr_closed : every (GhostNGram.checkLocal c3379M c3379S 1) c3379tlr.values = true := by
  decide +kernel
theorem c3379tl_closed : every (GhostNGram.checkLocal c3379M c3379S 1) c3379tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3379tll c3379tlr (by decide +kernel) c3379tll_closed c3379tlr_closed
theorem c3379trl_closed : every (GhostNGram.checkLocal c3379M c3379S 1) c3379trl.values = true := by
  decide +kernel
theorem c3379trr_closed : every (GhostNGram.checkLocal c3379M c3379S 1) c3379trr.values = true := by
  decide +kernel
theorem c3379tr_closed : every (GhostNGram.checkLocal c3379M c3379S 1) c3379tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c3379trl c3379trr (by decide +kernel) c3379trl_closed c3379trr_closed
theorem c3379t_closed : every (GhostNGram.checkLocal c3379M c3379S 1) c3379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3379tl c3379tr (by decide +kernel) c3379tl_closed c3379tr_closed
noncomputable def c3379 : VerifiedNonhalting4 := ⟨c3379M,
  GhostNGram.check_neverHalts c3379M c3379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3379t_closed)⟩
noncomputable def c3380M : Machine 4 := unpackMachine4 9838715217
noncomputable def c3380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c130f4f3d33c0ff000c0c303cc0301
noncomputable def c3380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3ff0f033fccf3ff83f300c833233fbc0f
noncomputable def c3380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3380tl c3380tr
noncomputable def c3380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3380t⟩
theorem c3380tl_closed : every (GhostNGram.checkLocal c3380M c3380S 1) c3380tl.values = true := by
  decide +kernel
theorem c3380tr_closed : every (GhostNGram.checkLocal c3380M c3380S 1) c3380tr.values = true := by
  decide +kernel
theorem c3380t_closed : every (GhostNGram.checkLocal c3380M c3380S 1) c3380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3380tl c3380tr (by decide +kernel) c3380tl_closed c3380tr_closed
noncomputable def c3380 : VerifiedNonhalting4 := ⟨c3380M,
  GhostNGram.check_neverHalts c3380M c3380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3380t_closed)⟩
noncomputable def c3381M : Machine 4 := unpackMachine4 11118715217
noncomputable def c3381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3e0cf8f3e30fbc320ccbc3ef3f40c133f4cf000c3c303fc03fd
noncomputable def c3381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33fff3f03c3cf0fcccf3f3cfffef3f8ffef0ccff3
noncomputable def c3381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3381tl c3381tr
noncomputable def c3381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3381t⟩
theorem c3381tl_closed : every (GhostNGram.checkLocal c3381M c3381S 1) c3381tl.values = true := by
  decide +kernel
theorem c3381tr_closed : every (GhostNGram.checkLocal c3381M c3381S 1) c3381tr.values = true := by
  decide +kernel
theorem c3381t_closed : every (GhostNGram.checkLocal c3381M c3381S 1) c3381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3381tl c3381tr (by decide +kernel) c3381tl_closed c3381tr_closed
noncomputable def c3381 : VerifiedNonhalting4 := ⟨c3381M,
  GhostNGram.check_neverHalts c3381M c3381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3381t_closed)⟩
noncomputable def c3382M : Machine 4 := unpackMachine4 16238715217
noncomputable def c3382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffdf0c83fd33f7cfd3ff7c010304cf000c3c303fc3c3d
noncomputable def c3382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffc330fcccfe30fbc3e3ffbc3f
noncomputable def c3382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3382tl c3382tr
noncomputable def c3382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3382t⟩
theorem c3382tl_closed : every (GhostNGram.checkLocal c3382M c3382S 1) c3382tl.values = true := by
  decide +kernel
theorem c3382tr_closed : every (GhostNGram.checkLocal c3382M c3382S 1) c3382tr.values = true := by
  decide +kernel
theorem c3382t_closed : every (GhostNGram.checkLocal c3382M c3382S 1) c3382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3382tl c3382tr (by decide +kernel) c3382tl_closed c3382tr_closed
noncomputable def c3382 : VerifiedNonhalting4 := ⟨c3382M,
  GhostNGram.check_neverHalts c3382M c3382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3382t_closed)⟩
noncomputable def c3383M : Machine 4 := unpackMachine4 17518715217
noncomputable def c3383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332f0fbcfd0ff7c323fc00c100c3c3033c0cfd
noncomputable def c3383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0cc3f3f3f8ffefffbc3f
noncomputable def c3383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3383tl c3383tr
noncomputable def c3383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3383t⟩
theorem c3383tl_closed : every (GhostNGram.checkLocal c3383M c3383S 1) c3383tl.values = true := by
  decide +kernel
theorem c3383tr_closed : every (GhostNGram.checkLocal c3383M c3383S 1) c3383tr.values = true := by
  decide +kernel
theorem c3383t_closed : every (GhostNGram.checkLocal c3383M c3383S 1) c3383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3383tl c3383tr (by decide +kernel) c3383tl_closed c3383tr_closed
noncomputable def c3383 : VerifiedNonhalting4 := ⟨c3383M,
  GhostNGram.check_neverHalts c3383M c3383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3383t_closed)⟩
noncomputable def c3384M : Machine 4 := unpackMachine4 18798715217
noncomputable def c3384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccbcfd0ff7c323fc00c100c3c3033c0cfd
noncomputable def c3384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f3ffbc330fcccff
noncomputable def c3384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3384tl c3384tr
noncomputable def c3384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3384t⟩
theorem c3384tl_closed : every (GhostNGram.checkLocal c3384M c3384S 1) c3384tl.values = true := by
  decide +kernel
theorem c3384tr_closed : every (GhostNGram.checkLocal c3384M c3384S 1) c3384tr.values = true := by
  decide +kernel
theorem c3384t_closed : every (GhostNGram.checkLocal c3384M c3384S 1) c3384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3384tl c3384tr (by decide +kernel) c3384tl_closed c3384tr_closed
noncomputable def c3384 : VerifiedNonhalting4 := ⟨c3384M,
  GhostNGram.check_neverHalts c3384M c3384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3384t_closed)⟩
noncomputable def c3385M : Machine 4 := unpackMachine4 22638715217
noncomputable def c3385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff0ffc3f333f8ffef0fcffd33f43fd030403033c0ff00f04332
noncomputable def c3385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3385t⟩
theorem c3385t_closed : every (GhostNGram.checkLocal c3385M c3385S 1) c3385t.values = true := by
  decide +kernel
noncomputable def c3385 : VerifiedNonhalting4 := ⟨c3385M,
  GhostNGram.check_neverHalts c3385M c3385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3385t_closed)⟩
noncomputable def c3386M : Machine 4 := unpackMachine4 23918715217
noncomputable def c3386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff3ff83f3f0fc3fd0cc8ff000c0cf00304cfe
noncomputable def c3386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3386t⟩
theorem c3386t_closed : every (GhostNGram.checkLocal c3386M c3386S 1) c3386t.values = true := by
  decide +kernel
noncomputable def c3386 : VerifiedNonhalting4 := ⟨c3386M,
  GhostNGram.check_neverHalts c3386M c3386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3386t_closed)⟩
noncomputable def c3387M : Machine 4 := unpackMachine4 25198715217
noncomputable def c3387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3f3f0ffcff33f83fd0cc8ff000c0cf00304ffe
noncomputable def c3387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3387t⟩
theorem c3387t_closed : every (GhostNGram.checkLocal c3387M c3387S 1) c3387t.values = true := by
  decide +kernel
noncomputable def c3387 : VerifiedNonhalting4 := ⟨c3387M,
  GhostNGram.check_neverHalts c3387M c3387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3387t_closed)⟩
noncomputable def c3388M : Machine 4 := unpackMachine4 891515237
noncomputable def c3388tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333ccf0f3033ccc0f33c0cc00f30c3ccc0333000c0033330f0000c030f000030c0cc
noncomputable def c3388tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3fdc0ff4c3fdc0307ffcc0030403fdcff33cfcc0ff330fccfcf300fcc33f30ffcc
noncomputable def c3388tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c3388tll c3388tlr
noncomputable def c3388trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3feccff8f3fefffcb3ff23ffc833fef3fcb0ff233fcbc332c0cc8c33203fc83ff2
noncomputable def c3388trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff3cffccfff3f3fcf0ff333fcc3ff3ffffb3ffe3fffbcffec3ff8cffe0fff80ff3
noncomputable def c3388tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c3388trl c3388trr
noncomputable def c3388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c3388tl c3388tr
noncomputable def c3388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3388t⟩
theorem c3388tll_closed : every (GhostNGram.checkLocal c3388M c3388S 2) c3388tll.values = true := by
  decide +kernel
theorem c3388tlr_closed : every (GhostNGram.checkLocal c3388M c3388S 2) c3388tlr.values = true := by
  decide +kernel
theorem c3388tl_closed : every (GhostNGram.checkLocal c3388M c3388S 2) c3388tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c3388tll c3388tlr (by decide +kernel) c3388tll_closed c3388tlr_closed
theorem c3388trl_closed : every (GhostNGram.checkLocal c3388M c3388S 2) c3388trl.values = true := by
  decide +kernel
theorem c3388trr_closed : every (GhostNGram.checkLocal c3388M c3388S 2) c3388trr.values = true := by
  decide +kernel
theorem c3388tr_closed : every (GhostNGram.checkLocal c3388M c3388S 2) c3388tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c3388trl c3388trr (by decide +kernel) c3388trl_closed c3388trr_closed
theorem c3388t_closed : every (GhostNGram.checkLocal c3388M c3388S 2) c3388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c3388tl c3388tr (by decide +kernel) c3388tl_closed c3388tr_closed
noncomputable def c3388 : VerifiedNonhalting4 := ⟨c3388M,
  GhostNGram.check_neverHalts c3388M c3388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3388t_closed)⟩
noncomputable def c3389M : Machine 4 := unpackMachine4 891515257
noncomputable def c3389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff703dc3f43fd3330fcc00c0cf03fc00c1
noncomputable def c3389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcfffe33cc3f3f3f83fe0fcbc3e33f8ffe
noncomputable def c3389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3389tl c3389tr
noncomputable def c3389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3389t⟩
theorem c3389tl_closed : every (GhostNGram.checkLocal c3389M c3389S 1) c3389tl.values = true := by
  decide +kernel
theorem c3389tr_closed : every (GhostNGram.checkLocal c3389M c3389S 1) c3389tr.values = true := by
  decide +kernel
theorem c3389t_closed : every (GhostNGram.checkLocal c3389M c3389S 1) c3389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3389tl c3389tr (by decide +kernel) c3389tl_closed c3389tr_closed
noncomputable def c3389 : VerifiedNonhalting4 := ⟨c3389M,
  GhostNGram.check_neverHalts c3389M c3389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3389t_closed)⟩
noncomputable def c3390M : Machine 4 := unpackMachine4 891515277
noncomputable def c3390tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcc3ff3033cc3cf33f3ccfc030f0cc000c330300c3c3f0cc
noncomputable def c3390tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfcbf0f20cfc8f3f2f00c8033200307c0fd00ff4f0f2
noncomputable def c3390tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262092) c3390tll c3390tlr
noncomputable def c3390trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffbf0fe30ffbc3fef00f8c0fe0ffc8fff2fffcbc0fe
noncomputable def c3390trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcffffe3cfcff3f3f3ff83ffefcff80ffe33ff8fffe
noncomputable def c3390tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62462) c3390trl c3390trr
noncomputable def c3390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c3390tl c3390tr
noncomputable def c3390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c3390t⟩
theorem c3390tll_closed : every (GhostNGram.checkLocal c3390M c3390S 2) c3390tll.values = true := by
  decide +kernel
theorem c3390tlr_closed : every (GhostNGram.checkLocal c3390M c3390S 2) c3390tlr.values = true := by
  decide +kernel
theorem c3390tl_closed : every (GhostNGram.checkLocal c3390M c3390S 2) c3390tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262092) c3390tll c3390tlr (by decide +kernel) c3390tll_closed c3390tlr_closed
theorem c3390trl_closed : every (GhostNGram.checkLocal c3390M c3390S 2) c3390trl.values = true := by
  decide +kernel
theorem c3390trr_closed : every (GhostNGram.checkLocal c3390M c3390S 2) c3390trr.values = true := by
  decide +kernel
theorem c3390tr_closed : every (GhostNGram.checkLocal c3390M c3390S 2) c3390tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62462) c3390trl c3390trr (by decide +kernel) c3390trl_closed c3390trr_closed
theorem c3390t_closed : every (GhostNGram.checkLocal c3390M c3390S 2) c3390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c3390tl c3390tr (by decide +kernel) c3390tl_closed c3390tr_closed
noncomputable def c3390 : VerifiedNonhalting4 := ⟨c3390M,
  GhostNGram.check_neverHalts c3390M c3390S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3390t_closed)⟩
noncomputable def c3391M : Machine 4 := unpackMachine4 891515477
noncomputable def c3391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccffefffbcfef0f8cfe0ff833203043fd33f003033c0ff03ff03f2
noncomputable def c3391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3391t⟩
theorem c3391t_closed : every (GhostNGram.checkLocal c3391M c3391S 1) c3391t.values = true := by
  decide +kernel
noncomputable def c3391 : VerifiedNonhalting4 := ⟨c3391M,
  GhostNGram.check_neverHalts c3391M c3391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3391t_closed)⟩
noncomputable def c3392M : Machine 4 := unpackMachine4 6014715217
noncomputable def c3392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c03333f8ffe0fccc3233f43fd3fc0030f0c0cf00304332
noncomputable def c3392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3392t⟩
theorem c3392t_closed : every (GhostNGram.checkLocal c3392M c3392S 1) c3392t.values = true := by
  decide +kernel
noncomputable def c3392 : VerifiedNonhalting4 := ⟨c3392M,
  GhostNGram.check_neverHalts c3392M c3392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3392t_closed)⟩
noncomputable def c3393M : Machine 4 := unpackMachine4 18814715217
noncomputable def c3393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccbcfd0ff7c323fc00c100c3c3033c0cfd
noncomputable def c3393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f3ffbc330fcccff
noncomputable def c3393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3393tl c3393tr
noncomputable def c3393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3393t⟩
theorem c3393tl_closed : every (GhostNGram.checkLocal c3393M c3393S 1) c3393tl.values = true := by
  decide +kernel
theorem c3393tr_closed : every (GhostNGram.checkLocal c3393M c3393S 1) c3393tr.values = true := by
  decide +kernel
theorem c3393t_closed : every (GhostNGram.checkLocal c3393M c3393S 1) c3393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3393tl c3393tr (by decide +kernel) c3393tl_closed c3393tr_closed
noncomputable def c3393 : VerifiedNonhalting4 := ⟨c3393M,
  GhostNGram.check_neverHalts c3393M c3393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3393t_closed)⟩
noncomputable def c3394M : Machine 4 := unpackMachine4 2177915237
noncomputable def c3394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdc3043fdcf330cc0f300c1c033ff00033cf000c0cf03fc00cc
noncomputable def c3394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33fff3333c3cfcfcff320fcf332fff43323cc8ff3
noncomputable def c3394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3394tl c3394tr
noncomputable def c3394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3394t⟩
theorem c3394tl_closed : every (GhostNGram.checkLocal c3394M c3394S 1) c3394tl.values = true := by
  decide +kernel
theorem c3394tr_closed : every (GhostNGram.checkLocal c3394M c3394S 1) c3394tr.values = true := by
  decide +kernel
theorem c3394t_closed : every (GhostNGram.checkLocal c3394M c3394S 1) c3394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3394tl c3394tr (by decide +kernel) c3394tl_closed c3394tr_closed
noncomputable def c3394 : VerifiedNonhalting4 := ⟨c3394M,
  GhostNGram.check_neverHalts c3394M c3394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3394t_closed)⟩
noncomputable def c3395M : Machine 4 := unpackMachine4 2177915297
noncomputable def c3395tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cc003300c0330ff000c0cf0f3c3ff0
noncomputable def c3395tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8ffdfff43fdcf300c1c3073fd
noncomputable def c3395tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c3395tll c3395tlr
noncomputable def c3395trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfccc333ccbf3200cfc33
noncomputable def c3395trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf003c0cf333c3cf
noncomputable def c3395tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c3395trl c3395trr
noncomputable def c3395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3395tl c3395tr
noncomputable def c3395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3395t⟩
theorem c3395tll_closed : every (GhostNGram.checkLocal c3395M c3395S 1) c3395tll.values = true := by
  decide +kernel
theorem c3395tlr_closed : every (GhostNGram.checkLocal c3395M c3395S 1) c3395tlr.values = true := by
  decide +kernel
theorem c3395tl_closed : every (GhostNGram.checkLocal c3395M c3395S 1) c3395tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c3395tll c3395tlr (by decide +kernel) c3395tll_closed c3395tlr_closed
theorem c3395trl_closed : every (GhostNGram.checkLocal c3395M c3395S 1) c3395trl.values = true := by
  decide +kernel
theorem c3395trr_closed : every (GhostNGram.checkLocal c3395M c3395S 1) c3395trr.values = true := by
  decide +kernel
theorem c3395tr_closed : every (GhostNGram.checkLocal c3395M c3395S 1) c3395tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c3395trl c3395trr (by decide +kernel) c3395trl_closed c3395trr_closed
theorem c3395t_closed : every (GhostNGram.checkLocal c3395M c3395S 1) c3395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3395tl c3395tr (by decide +kernel) c3395tl_closed c3395tr_closed
noncomputable def c3395 : VerifiedNonhalting4 := ⟨c3395M,
  GhostNGram.check_neverHalts c3395M c3395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3395t_closed)⟩
noncomputable def c3396M : Machine 4 := unpackMachine4 2177915337
noncomputable def c3396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3f3333c3fd03040fd0ccb0ccc03330c33c003030c0f303fc33cc
noncomputable def c3396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3396t⟩
theorem c3396t_closed : every (GhostNGram.checkLocal c3396M c3396S 1) c3396t.values = true := by
  decide +kernel
noncomputable def c3396 : VerifiedNonhalting4 := ⟨c3396M,
  GhostNGram.check_neverHalts c3396M c3396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3396t_closed)⟩
noncomputable def c3397M : Machine 4 := unpackMachine4 2177915377
noncomputable def c3397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccf3300c03330ccf3c0ff000c3c3033c3ff0
noncomputable def c3397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3f3333c3cf30c833233f43fd3ff4f32
noncomputable def c3397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3397tl c3397tr
noncomputable def c3397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3397t⟩
theorem c3397tl_closed : every (GhostNGram.checkLocal c3397M c3397S 1) c3397tl.values = true := by
  decide +kernel
theorem c3397tr_closed : every (GhostNGram.checkLocal c3397M c3397S 1) c3397tr.values = true := by
  decide +kernel
theorem c3397t_closed : every (GhostNGram.checkLocal c3397M c3397S 1) c3397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3397tl c3397tr (by decide +kernel) c3397tl_closed c3397tr_closed
noncomputable def c3397 : VerifiedNonhalting4 := ⟨c3397M,
  GhostNGram.check_neverHalts c3397M c3397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3397t_closed)⟩
noncomputable def c3398M : Machine 4 := unpackMachine4 2177915437
noncomputable def c3398tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f3ff0c0f0c3c33c3cf000c0c30f0c0ff0
noncomputable def c3398tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7ffc03070c10ff33fcc3f0cfcf3f0ffc
noncomputable def c3398tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c3398tll c3398tlr
noncomputable def c3398trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8332ccc8f32cff4ffd33f7cfd0ff7ffd
noncomputable def c3398trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccfcfccff3ffcfccf
noncomputable def c3398tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c3398trl c3398trr
noncomputable def c3398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3398tl c3398tr
noncomputable def c3398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3398t⟩
theorem c3398tll_closed : every (GhostNGram.checkLocal c3398M c3398S 1) c3398tll.values = true := by
  decide +kernel
theorem c3398tlr_closed : every (GhostNGram.checkLocal c3398M c3398S 1) c3398tlr.values = true := by
  decide +kernel
theorem c3398tl_closed : every (GhostNGram.checkLocal c3398M c3398S 1) c3398tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c3398tll c3398tlr (by decide +kernel) c3398tll_closed c3398tlr_closed
theorem c3398trl_closed : every (GhostNGram.checkLocal c3398M c3398S 1) c3398trl.values = true := by
  decide +kernel
theorem c3398trr_closed : every (GhostNGram.checkLocal c3398M c3398S 1) c3398trr.values = true := by
  decide +kernel
theorem c3398tr_closed : every (GhostNGram.checkLocal c3398M c3398S 1) c3398tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c3398trl c3398trr (by decide +kernel) c3398trl_closed c3398trr_closed
theorem c3398t_closed : every (GhostNGram.checkLocal c3398M c3398S 1) c3398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3398tl c3398tr (by decide +kernel) c3398tl_closed c3398tr_closed
noncomputable def c3398 : VerifiedNonhalting4 := ⟨c3398M,
  GhostNGram.check_neverHalts c3398M c3398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3398t_closed)⟩
noncomputable def c3399M : Machine 4 := unpackMachine4 2177915537
noncomputable def c3399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf0ff43320fcf0fccff0ff000c0cf0c0f00c1
noncomputable def c3399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3399t⟩
theorem c3399t_closed : every (GhostNGram.checkLocal c3399M c3399S 1) c3399t.values = true := by
  decide +kernel
noncomputable def c3399 : VerifiedNonhalting4 := ⟨c3399M,
  GhostNGram.check_neverHalts c3399M c3399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3399t_closed)⟩
noncomputable def c3400M : Machine 4 := unpackMachine4 4744315217
noncomputable def c3400tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf400103070c1f3c0ff000c0c3033c3ff0
noncomputable def c3400tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333200cb0320cc8ffdc3f43fdcff7ffd
noncomputable def c3400tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3400tll c3400tlr
noncomputable def c3400trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cf380f3c3cf0cefccb00e03383ce
noncomputable def c3400trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccf3fcfff3303fccf
noncomputable def c3400tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c3400trl c3400trr
noncomputable def c3400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3400tl c3400tr
noncomputable def c3400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3400t⟩
theorem c3400tll_closed : every (GhostNGram.checkLocal c3400M c3400S 1) c3400tll.values = true := by
  decide +kernel
theorem c3400tlr_closed : every (GhostNGram.checkLocal c3400M c3400S 1) c3400tlr.values = true := by
  decide +kernel
theorem c3400tl_closed : every (GhostNGram.checkLocal c3400M c3400S 1) c3400tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3400tll c3400tlr (by decide +kernel) c3400tll_closed c3400tlr_closed
theorem c3400trl_closed : every (GhostNGram.checkLocal c3400M c3400S 1) c3400trl.values = true := by
  decide +kernel
theorem c3400trr_closed : every (GhostNGram.checkLocal c3400M c3400S 1) c3400trr.values = true := by
  decide +kernel
theorem c3400tr_closed : every (GhostNGram.checkLocal c3400M c3400S 1) c3400tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c3400trl c3400trr (by decide +kernel) c3400trl_closed c3400trr_closed
theorem c3400t_closed : every (GhostNGram.checkLocal c3400M c3400S 1) c3400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3400tl c3400tr (by decide +kernel) c3400tl_closed c3400tr_closed
noncomputable def c3400 : VerifiedNonhalting4 := ⟨c3400M,
  GhostNGram.check_neverHalts c3400M c3400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3400t_closed)⟩
noncomputable def c3401M : Machine 4 := unpackMachine4 4747515217
noncomputable def c3401tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307ff00307cf000c0c3033c0ff0
noncomputable def c3401tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc80320cc8ffdc3f43fdcff7ffd
noncomputable def c3401tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3401tll c3401tlr
noncomputable def c3401trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3cecf380cefcc800ec03b0ce
noncomputable def c3401trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf3fcfff3333c3cf
noncomputable def c3401tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c3401trl c3401trr
noncomputable def c3401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3401tl c3401tr
noncomputable def c3401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3401t⟩
theorem c3401tll_closed : every (GhostNGram.checkLocal c3401M c3401S 1) c3401tll.values = true := by
  decide +kernel
theorem c3401tlr_closed : every (GhostNGram.checkLocal c3401M c3401S 1) c3401tlr.values = true := by
  decide +kernel
theorem c3401tl_closed : every (GhostNGram.checkLocal c3401M c3401S 1) c3401tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3401tll c3401tlr (by decide +kernel) c3401tll_closed c3401tlr_closed
theorem c3401trl_closed : every (GhostNGram.checkLocal c3401M c3401S 1) c3401trl.values = true := by
  decide +kernel
theorem c3401trr_closed : every (GhostNGram.checkLocal c3401M c3401S 1) c3401trr.values = true := by
  decide +kernel
theorem c3401tr_closed : every (GhostNGram.checkLocal c3401M c3401S 1) c3401tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c3401trl c3401trr (by decide +kernel) c3401trl_closed c3401trr_closed
theorem c3401t_closed : every (GhostNGram.checkLocal c3401M c3401S 1) c3401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3401tl c3401tr (by decide +kernel) c3401tl_closed c3401tr_closed
noncomputable def c3401 : VerifiedNonhalting4 := ⟨c3401M,
  GhostNGram.check_neverHalts c3401M c3401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3401t_closed)⟩
noncomputable def c3402M : Machine 4 := unpackMachine4 4750715217
noncomputable def c3402tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40c1c3040fdf3c0ff000c0c3033c3ff0
noncomputable def c3402tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xeccc8f32fcc8032cff4ffdfff4332
noncomputable def c3402tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3402tll c3402tlr
noncomputable def c3402trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f330cfc330fcf3ce033b0ce0f38033
noncomputable def c3402trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccfffcc00f033fccf
noncomputable def c3402tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c3402trl c3402trr
noncomputable def c3402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c3402tl c3402tr
noncomputable def c3402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3402t⟩
theorem c3402tll_closed : every (GhostNGram.checkLocal c3402M c3402S 1) c3402tll.values = true := by
  decide +kernel
theorem c3402tlr_closed : every (GhostNGram.checkLocal c3402M c3402S 1) c3402tlr.values = true := by
  decide +kernel
theorem c3402tl_closed : every (GhostNGram.checkLocal c3402M c3402S 1) c3402tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3402tll c3402tlr (by decide +kernel) c3402tll_closed c3402tlr_closed
theorem c3402trl_closed : every (GhostNGram.checkLocal c3402M c3402S 1) c3402trl.values = true := by
  decide +kernel
theorem c3402trr_closed : every (GhostNGram.checkLocal c3402M c3402S 1) c3402trr.values = true := by
  decide +kernel
theorem c3402tr_closed : every (GhostNGram.checkLocal c3402M c3402S 1) c3402tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c3402trl c3402trr (by decide +kernel) c3402trl_closed c3402trr_closed
theorem c3402t_closed : every (GhostNGram.checkLocal c3402M c3402S 1) c3402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c3402tl c3402tr (by decide +kernel) c3402tl_closed c3402tr_closed
noncomputable def c3402 : VerifiedNonhalting4 := ⟨c3402M,
  GhostNGram.check_neverHalts c3402M c3402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3402t_closed)⟩
noncomputable def c3403M : Machine 4 := unpackMachine4 4757115217
noncomputable def c3403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3f3333f0cec03b30ecf383fd03040fd33c003030c0f303fc0332
noncomputable def c3403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3403t⟩
theorem c3403t_closed : every (GhostNGram.checkLocal c3403M c3403S 1) c3403t.values = true := by
  decide +kernel
noncomputable def c3403 : VerifiedNonhalting4 := ⟨c3403M,
  GhostNGram.check_neverHalts c3403M c3403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3403t_closed)⟩
noncomputable def c3404M : Machine 4 := unpackMachine4 4760315217
noncomputable def c3404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f4c013c040c133c0ff000c0c303cc0001
noncomputable def c3404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3f3ce0fccccfc03b30e00c8332003b0ce
noncomputable def c3404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3404tl c3404tr
noncomputable def c3404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3404t⟩
theorem c3404tl_closed : every (GhostNGram.checkLocal c3404M c3404S 1) c3404tl.values = true := by
  decide +kernel
theorem c3404tr_closed : every (GhostNGram.checkLocal c3404M c3404S 1) c3404tr.values = true := by
  decide +kernel
theorem c3404t_closed : every (GhostNGram.checkLocal c3404M c3404S 1) c3404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3404tl c3404tr (by decide +kernel) c3404tl_closed c3404tr_closed
noncomputable def c3404 : VerifiedNonhalting4 := ⟨c3404M,
  GhostNGram.check_neverHalts c3404M c3404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3404t_closed)⟩
noncomputable def c3405M : Machine 4 := unpackMachine4 4763515217
noncomputable def c3405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffd30c80c133f43fdf3c0ff000c3c3033c3ff0
noncomputable def c3405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3f3333c3cfc3383ce3ccb00e033b3ce
noncomputable def c3405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3405tl c3405tr
noncomputable def c3405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3405t⟩
theorem c3405tl_closed : every (GhostNGram.checkLocal c3405M c3405S 1) c3405tl.values = true := by
  decide +kernel
theorem c3405tr_closed : every (GhostNGram.checkLocal c3405M c3405S 1) c3405tr.values = true := by
  decide +kernel
theorem c3405t_closed : every (GhostNGram.checkLocal c3405M c3405S 1) c3405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3405tl c3405tr (by decide +kernel) c3405tl_closed c3405tr_closed
noncomputable def c3405 : VerifiedNonhalting4 := ⟨c3405M,
  GhostNGram.check_neverHalts c3405M c3405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3405t_closed)⟩
noncomputable def c3406M : Machine 4 := unpackMachine4 4766715217
noncomputable def c3406tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40c1c3040fdf3c0ff000c0c3033c3ff0
noncomputable def c3406tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x338f32fccb00ec0c8332cff4ffdfff7332
noncomputable def c3406tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3406tll c3406tlr
noncomputable def c3406trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccf33fccccf3f0cc3330f3b3ce30cf333
noncomputable def c3406trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcff03cccfcfccff3ffcfccf
noncomputable def c3406tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c3406trl c3406trr
noncomputable def c3406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c3406tl c3406tr
noncomputable def c3406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3406t⟩
theorem c3406tll_closed : every (GhostNGram.checkLocal c3406M c3406S 1) c3406tll.values = true := by
  decide +kernel
theorem c3406tlr_closed : every (GhostNGram.checkLocal c3406M c3406S 1) c3406tlr.values = true := by
  decide +kernel
theorem c3406tl_closed : every (GhostNGram.checkLocal c3406M c3406S 1) c3406tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3406tll c3406tlr (by decide +kernel) c3406tll_closed c3406tlr_closed
theorem c3406trl_closed : every (GhostNGram.checkLocal c3406M c3406S 1) c3406trl.values = true := by
  decide +kernel
theorem c3406trr_closed : every (GhostNGram.checkLocal c3406M c3406S 1) c3406trr.values = true := by
  decide +kernel
theorem c3406tr_closed : every (GhostNGram.checkLocal c3406M c3406S 1) c3406tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c3406trl c3406trr (by decide +kernel) c3406trl_closed c3406trr_closed
theorem c3406t_closed : every (GhostNGram.checkLocal c3406M c3406S 1) c3406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c3406tl c3406tr (by decide +kernel) c3406tl_closed c3406tr_closed
noncomputable def c3406 : VerifiedNonhalting4 := ⟨c3406M,
  GhostNGram.check_neverHalts c3406M c3406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3406t_closed)⟩
noncomputable def c3407M : Machine 4 := unpackMachine4 4776315217
noncomputable def c3407tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d30040c1c304ff000c0cf0f3c3ff0
noncomputable def c3407tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccb3323ccbffd0ff73fd3ff4332
noncomputable def c3407tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3407tll c3407tlr
noncomputable def c3407trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcc3fec0f80fec3fb3fe
noncomputable def c3407trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c3407tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c3407trl c3407trr
noncomputable def c3407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c3407tl c3407tr
noncomputable def c3407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3407t⟩
theorem c3407tll_closed : every (GhostNGram.checkLocal c3407M c3407S 1) c3407tll.values = true := by
  decide +kernel
theorem c3407tlr_closed : every (GhostNGram.checkLocal c3407M c3407S 1) c3407tlr.values = true := by
  decide +kernel
theorem c3407tl_closed : every (GhostNGram.checkLocal c3407M c3407S 1) c3407tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3407tll c3407tlr (by decide +kernel) c3407tll_closed c3407tlr_closed
theorem c3407trl_closed : every (GhostNGram.checkLocal c3407M c3407S 1) c3407trl.values = true := by
  decide +kernel
theorem c3407trr_closed : every (GhostNGram.checkLocal c3407M c3407S 1) c3407trr.values = true := by
  decide +kernel
theorem c3407tr_closed : every (GhostNGram.checkLocal c3407M c3407S 1) c3407tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c3407trl c3407trr (by decide +kernel) c3407trl_closed c3407trr_closed
theorem c3407t_closed : every (GhostNGram.checkLocal c3407M c3407S 1) c3407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c3407tl c3407tr (by decide +kernel) c3407tl_closed c3407tr_closed
noncomputable def c3407 : VerifiedNonhalting4 := ⟨c3407M,
  GhostNGram.check_neverHalts c3407M c3407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3407t_closed)⟩
noncomputable def c3408M : Machine 4 := unpackMachine4 4779515217
noncomputable def c3408tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40c1c304cfdf3c0ff000c3c3033c3ff0
noncomputable def c3408tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f320ccb3323cc8c32cff4ffdfff7c32
noncomputable def c3408tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3408tll c3408tlr
noncomputable def c3408trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff83fecff8ffec3f8cfe30fbc3e03fbcfe
noncomputable def c3408trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccfcfccff3ffcfccf
noncomputable def c3408tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c3408trl c3408trr
noncomputable def c3408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c3408tl c3408tr
noncomputable def c3408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3408t⟩
theorem c3408tll_closed : every (GhostNGram.checkLocal c3408M c3408S 1) c3408tll.values = true := by
  decide +kernel
theorem c3408tlr_closed : every (GhostNGram.checkLocal c3408M c3408S 1) c3408tlr.values = true := by
  decide +kernel
theorem c3408tl_closed : every (GhostNGram.checkLocal c3408M c3408S 1) c3408tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3408tll c3408tlr (by decide +kernel) c3408tll_closed c3408tlr_closed
theorem c3408trl_closed : every (GhostNGram.checkLocal c3408M c3408S 1) c3408trl.values = true := by
  decide +kernel
theorem c3408trr_closed : every (GhostNGram.checkLocal c3408M c3408S 1) c3408trr.values = true := by
  decide +kernel
theorem c3408tr_closed : every (GhostNGram.checkLocal c3408M c3408S 1) c3408tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c3408trl c3408trr (by decide +kernel) c3408trl_closed c3408trr_closed
theorem c3408t_closed : every (GhostNGram.checkLocal c3408M c3408S 1) c3408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c3408tl c3408tr (by decide +kernel) c3408tl_closed c3408tr_closed
noncomputable def c3408 : VerifiedNonhalting4 := ⟨c3408M,
  GhostNGram.check_neverHalts c3408M c3408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3408t_closed)⟩
noncomputable def c3409M : Machine 4 := unpackMachine4 4782715217
noncomputable def c3409tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdffc00c1c307cf000c0c3033c0ff0
noncomputable def c3409tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8332cccbffd0ff73fd3ff7032
noncomputable def c3409tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3409tll c3409tlr
noncomputable def c3409trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f330cfc330fcc3fec0f80fec3fb3fe
noncomputable def c3409trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccfffccc0f333c3cf
noncomputable def c3409tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c3409trl c3409trr
noncomputable def c3409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3409tl c3409tr
noncomputable def c3409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3409t⟩
theorem c3409tll_closed : every (GhostNGram.checkLocal c3409M c3409S 1) c3409tll.values = true := by
  decide +kernel
theorem c3409tlr_closed : every (GhostNGram.checkLocal c3409M c3409S 1) c3409tlr.values = true := by
  decide +kernel
theorem c3409tl_closed : every (GhostNGram.checkLocal c3409M c3409S 1) c3409tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3409tll c3409tlr (by decide +kernel) c3409tll_closed c3409tlr_closed
theorem c3409trl_closed : every (GhostNGram.checkLocal c3409M c3409S 1) c3409trl.values = true := by
  decide +kernel
theorem c3409trr_closed : every (GhostNGram.checkLocal c3409M c3409S 1) c3409trr.values = true := by
  decide +kernel
theorem c3409tr_closed : every (GhostNGram.checkLocal c3409M c3409S 1) c3409tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c3409trl c3409trr (by decide +kernel) c3409trl_closed c3409trr_closed
theorem c3409t_closed : every (GhostNGram.checkLocal c3409M c3409S 1) c3409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3409tl c3409tr (by decide +kernel) c3409tl_closed c3409tr_closed
noncomputable def c3409 : VerifiedNonhalting4 := ⟨c3409M,
  GhostNGram.check_neverHalts c3409M c3409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3409t_closed)⟩
noncomputable def c3410M : Machine 4 := unpackMachine4 4789115217
noncomputable def c3410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfc3fb3fe0fcc3fd0cc8ff000c0cf0030703e
noncomputable def c3410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3410t⟩
theorem c3410t_closed : every (GhostNGram.checkLocal c3410M c3410S 1) c3410t.values = true := by
  decide +kernel
noncomputable def c3410 : VerifiedNonhalting4 := ⟨c3410M,
  GhostNGram.check_neverHalts c3410M c3410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3410t_closed)⟩
noncomputable def c3411M : Machine 4 := unpackMachine4 4792315217
noncomputable def c3411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3f3333f0fe0cfb33ecff83323f043fd030403033c0ff0330703e
noncomputable def c3411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3411t⟩
theorem c3411t_closed : every (GhostNGram.checkLocal c3411M c3411S 1) c3411t.values = true := by
  decide +kernel
noncomputable def c3411 : VerifiedNonhalting4 := ⟨c3411M,
  GhostNGram.check_neverHalts c3411M c3411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3411t_closed)⟩
noncomputable def c3412M : Machine 4 := unpackMachine4 4798715217
noncomputable def c3412tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdffc00c1c307cf000c0c3033c0ff0
noncomputable def c3412tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8332cccbffd0ff73fd3ff7032
noncomputable def c3412tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3412tll c3412tlr
noncomputable def c3412trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f333cfcf30fcc3fec0f80fec3fb3fe
noncomputable def c3412trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccfffcfc0f333c3cf
noncomputable def c3412tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c3412trl c3412trr
noncomputable def c3412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3412tl c3412tr
noncomputable def c3412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3412t⟩
theorem c3412tll_closed : every (GhostNGram.checkLocal c3412M c3412S 1) c3412tll.values = true := by
  decide +kernel
theorem c3412tlr_closed : every (GhostNGram.checkLocal c3412M c3412S 1) c3412tlr.values = true := by
  decide +kernel
theorem c3412tl_closed : every (GhostNGram.checkLocal c3412M c3412S 1) c3412tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3412tll c3412tlr (by decide +kernel) c3412tll_closed c3412tlr_closed
theorem c3412trl_closed : every (GhostNGram.checkLocal c3412M c3412S 1) c3412trl.values = true := by
  decide +kernel
theorem c3412trr_closed : every (GhostNGram.checkLocal c3412M c3412S 1) c3412trr.values = true := by
  decide +kernel
theorem c3412tr_closed : every (GhostNGram.checkLocal c3412M c3412S 1) c3412tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c3412trl c3412trr (by decide +kernel) c3412trl_closed c3412trr_closed
theorem c3412t_closed : every (GhostNGram.checkLocal c3412M c3412S 1) c3412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3412tl c3412tr (by decide +kernel) c3412tl_closed c3412tr_closed
noncomputable def c3412 : VerifiedNonhalting4 := ⟨c3412M,
  GhostNGram.check_neverHalts c3412M c3412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3412t_closed)⟩
noncomputable def c3413M : Machine 4 := unpackMachine4 8577915397
noncomputable def c3413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc330ff7f0c03043320c30c0cf030ff000c0cf00030f0c
noncomputable def c3413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccff03ff0ff33fff3003fcf33ccff330fccc0f
noncomputable def c3413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3413tl c3413tr
noncomputable def c3413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3413t⟩
theorem c3413tl_closed : every (GhostNGram.checkLocal c3413M c3413S 1) c3413tl.values = true := by
  decide +kernel
theorem c3413tr_closed : every (GhostNGram.checkLocal c3413M c3413S 1) c3413tr.values = true := by
  decide +kernel
theorem c3413t_closed : every (GhostNGram.checkLocal c3413M c3413S 1) c3413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3413tl c3413tr (by decide +kernel) c3413tl_closed c3413tr_closed
noncomputable def c3413 : VerifiedNonhalting4 := ⟨c3413M,
  GhostNGram.check_neverHalts c3413M c3413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3413t_closed)⟩
noncomputable def c3414M : Machine 4 := unpackMachine4 14977915237
noncomputable def c3414tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ccc0033c00cf033330f0000c300300c3c3f0f0
noncomputable def c3414tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0ff403fdc0ff700c13cf33f3cc00307c0c1
noncomputable def c3414tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258252) c3414tll c3414tlr
noncomputable def c3414trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cff3fccc80ff3c3fcfc332fcff40332c0cc8f332
noncomputable def c3414trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffff3fff3fffff3fffffcc33ffccffc3fff
noncomputable def c3414tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65523) c3414trl c3414trr
noncomputable def c3414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c3414tl c3414tr
noncomputable def c3414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c3414t⟩
theorem c3414tll_closed : every (GhostNGram.checkLocal c3414M c3414S 2) c3414tll.values = true := by
  decide +kernel
theorem c3414tlr_closed : every (GhostNGram.checkLocal c3414M c3414S 2) c3414tlr.values = true := by
  decide +kernel
theorem c3414tl_closed : every (GhostNGram.checkLocal c3414M c3414S 2) c3414tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258252) c3414tll c3414tlr (by decide +kernel) c3414tll_closed c3414tlr_closed
theorem c3414trl_closed : every (GhostNGram.checkLocal c3414M c3414S 2) c3414trl.values = true := by
  decide +kernel
theorem c3414trr_closed : every (GhostNGram.checkLocal c3414M c3414S 2) c3414trr.values = true := by
  decide +kernel
theorem c3414tr_closed : every (GhostNGram.checkLocal c3414M c3414S 2) c3414tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65523) c3414trl c3414trr (by decide +kernel) c3414trl_closed c3414trr_closed
theorem c3414t_closed : every (GhostNGram.checkLocal c3414M c3414S 2) c3414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c3414tl c3414tr (by decide +kernel) c3414tl_closed c3414tr_closed
noncomputable def c3414 : VerifiedNonhalting4 := ⟨c3414M,
  GhostNGram.check_neverHalts c3414M c3414S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3414t_closed)⟩
noncomputable def c3415M : Machine 4 := unpackMachine4 14977915337
noncomputable def c3415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc3f333fc3fdff300c10ccbf0cf030f0c003003033c0ff03033ccc
noncomputable def c3415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3415t⟩
theorem c3415t_closed : every (GhostNGram.checkLocal c3415M c3415S 1) c3415t.values = true := by
  decide +kernel
noncomputable def c3415 : VerifiedNonhalting4 := ⟨c3415M,
  GhostNGram.check_neverHalts c3415M c3415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3415t_closed)⟩
noncomputable def c3416M : Machine 4 := unpackMachine4 14977915537
noncomputable def c3416tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cfcf3f0ff000c0cf00fc3c3c
noncomputable def c3416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3f333fc3fdfff00c10f04332
noncomputable def c3416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c3416tl c3416tr
noncomputable def c3416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3416t⟩
theorem c3416tl_closed : every (GhostNGram.checkLocal c3416M c3416S 1) c3416tl.values = true := by
  decide +kernel
theorem c3416tr_closed : every (GhostNGram.checkLocal c3416M c3416S 1) c3416tr.values = true := by
  decide +kernel
theorem c3416t_closed : every (GhostNGram.checkLocal c3416M c3416S 1) c3416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c3416tl c3416tr (by decide +kernel) c3416tl_closed c3416tr_closed
noncomputable def c3416 : VerifiedNonhalting4 := ⟨c3416M,
  GhostNGram.check_neverHalts c3416M c3416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3416t_closed)⟩
noncomputable def c3417M : Machine 4 := unpackMachine4 16257915217
noncomputable def c3417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffffff43320fcfc3df3f4ff000c0cf003043fd
noncomputable def c3417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3417t⟩
theorem c3417t_closed : every (GhostNGram.checkLocal c3417M c3417S 1) c3417t.values = true := by
  decide +kernel
noncomputable def c3417 : VerifiedNonhalting4 := ⟨c3417M,
  GhostNGram.check_neverHalts c3417M c3417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3417t_closed)⟩
noncomputable def c3418M : Machine 4 := unpackMachine4 17544315217
noncomputable def c3418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33230cbc320ff4cfdf3f73fdc0f70010304cf000c3c303fc30fd
noncomputable def c3418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffff3f0ffcff0fcccf3f3ccfce333bcceff38ff3
noncomputable def c3418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c3418tl c3418tr
noncomputable def c3418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3418t⟩
theorem c3418tl_closed : every (GhostNGram.checkLocal c3418M c3418S 1) c3418tl.values = true := by
  decide +kernel
theorem c3418tr_closed : every (GhostNGram.checkLocal c3418M c3418S 1) c3418tr.values = true := by
  decide +kernel
theorem c3418t_closed : every (GhostNGram.checkLocal c3418M c3418S 1) c3418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c3418tl c3418tr (by decide +kernel) c3418tl_closed c3418tr_closed
noncomputable def c3418 : VerifiedNonhalting4 := ⟨c3418M,
  GhostNGram.check_neverHalts c3418M c3418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3418t_closed)⟩
noncomputable def c3419M : Machine 4 := unpackMachine4 17547515217
noncomputable def c3419tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40c1c3040fdf3c0ff000c0c3033c3ff0
noncomputable def c3419tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f320ccb3323cc8032cff4ffdfff7032
noncomputable def c3419tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3419tll c3419tlr
noncomputable def c3419trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff383cecf38fcec338ccec03bc0e033bcce
noncomputable def c3419trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccffcfccff3ffcfcff
noncomputable def c3419tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c3419trl c3419trr
noncomputable def c3419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c3419tl c3419tr
noncomputable def c3419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3419t⟩
theorem c3419tll_closed : every (GhostNGram.checkLocal c3419M c3419S 1) c3419tll.values = true := by
  decide +kernel
theorem c3419tlr_closed : every (GhostNGram.checkLocal c3419M c3419S 1) c3419tlr.values = true := by
  decide +kernel
theorem c3419tl_closed : every (GhostNGram.checkLocal c3419M c3419S 1) c3419tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3419tll c3419tlr (by decide +kernel) c3419tll_closed c3419tlr_closed
theorem c3419trl_closed : every (GhostNGram.checkLocal c3419M c3419S 1) c3419trl.values = true := by
  decide +kernel
theorem c3419trr_closed : every (GhostNGram.checkLocal c3419M c3419S 1) c3419trr.values = true := by
  decide +kernel
theorem c3419tr_closed : every (GhostNGram.checkLocal c3419M c3419S 1) c3419tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c3419trl c3419trr (by decide +kernel) c3419trl_closed c3419trr_closed
theorem c3419t_closed : every (GhostNGram.checkLocal c3419M c3419S 1) c3419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c3419tl c3419tr (by decide +kernel) c3419tl_closed c3419tr_closed
noncomputable def c3419 : VerifiedNonhalting4 := ⟨c3419M,
  GhostNGram.check_neverHalts c3419M c3419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3419t_closed)⟩
noncomputable def c3420M : Machine 4 := unpackMachine4 17550715217
noncomputable def c3420tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40c1c304cfdf3c0ff000c3c3033c3ff0
noncomputable def c3420tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0eccc8f32fcc8c32cff4ffdfff4332
noncomputable def c3420tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3420tll c3420tlr
noncomputable def c3420trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f330cfc330fcffce333bcce3f3b033
noncomputable def c3420trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccffffcf03fc3ffcff
noncomputable def c3420tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c3420trl c3420trr
noncomputable def c3420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c3420tl c3420tr
noncomputable def c3420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3420t⟩
theorem c3420tll_closed : every (GhostNGram.checkLocal c3420M c3420S 1) c3420tll.values = true := by
  decide +kernel
theorem c3420tlr_closed : every (GhostNGram.checkLocal c3420M c3420S 1) c3420tlr.values = true := by
  decide +kernel
theorem c3420tl_closed : every (GhostNGram.checkLocal c3420M c3420S 1) c3420tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3420tll c3420tlr (by decide +kernel) c3420tll_closed c3420tlr_closed
theorem c3420trl_closed : every (GhostNGram.checkLocal c3420M c3420S 1) c3420trl.values = true := by
  decide +kernel
theorem c3420trr_closed : every (GhostNGram.checkLocal c3420M c3420S 1) c3420trr.values = true := by
  decide +kernel
theorem c3420tr_closed : every (GhostNGram.checkLocal c3420M c3420S 1) c3420tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c3420trl c3420trr (by decide +kernel) c3420trl_closed c3420trr_closed
theorem c3420t_closed : every (GhostNGram.checkLocal c3420M c3420S 1) c3420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c3420tl c3420tr (by decide +kernel) c3420tl_closed c3420tr_closed
noncomputable def c3420 : VerifiedNonhalting4 := ⟨c3420M,
  GhostNGram.check_neverHalts c3420M c3420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3420t_closed)⟩
noncomputable def c3421M : Machine 4 := unpackMachine4 17560315217
noncomputable def c3421tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf00c3c3f0f00f3c3f330000c3f030ff0c3ff30
noncomputable def c3421tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3fd3c3f4fcfd00ff4333dfffc000c1030f43f3d
noncomputable def c3421tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c3421tll c3421tlr
noncomputable def c3421trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcce0cc383f0e3c338f3323c0c8fc3200cc8ff32
noncomputable def c3421trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc0cff0cffc303f3ff3800f303fcc3c3f
noncomputable def c3421tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c3421trl c3421trr
noncomputable def c3421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c3421tl c3421tr
noncomputable def c3421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3421t⟩
theorem c3421tll_closed : every (GhostNGram.checkLocal c3421M c3421S 2) c3421tll.values = true := by
  decide +kernel
theorem c3421tlr_closed : every (GhostNGram.checkLocal c3421M c3421S 2) c3421tlr.values = true := by
  decide +kernel
theorem c3421tl_closed : every (GhostNGram.checkLocal c3421M c3421S 2) c3421tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c3421tll c3421tlr (by decide +kernel) c3421tll_closed c3421tlr_closed
theorem c3421trl_closed : every (GhostNGram.checkLocal c3421M c3421S 2) c3421trl.values = true := by
  decide +kernel
theorem c3421trr_closed : every (GhostNGram.checkLocal c3421M c3421S 2) c3421trr.values = true := by
  decide +kernel
theorem c3421tr_closed : every (GhostNGram.checkLocal c3421M c3421S 2) c3421tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c3421trl c3421trr (by decide +kernel) c3421trl_closed c3421trr_closed
theorem c3421t_closed : every (GhostNGram.checkLocal c3421M c3421S 2) c3421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c3421tl c3421tr (by decide +kernel) c3421tl_closed c3421tr_closed
noncomputable def c3421 : VerifiedNonhalting4 := ⟨c3421M,
  GhostNGram.check_neverHalts c3421M c3421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3421t_closed)⟩
noncomputable def c3422M : Machine 4 := unpackMachine4 17563515217
noncomputable def c3422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc80fd0ff403233c0ff000c0c303cc00c1
noncomputable def c3422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfffff383f333fff0e303bc0e3c3bcce
noncomputable def c3422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c3422tl c3422tr
noncomputable def c3422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3422t⟩
theorem c3422tl_closed : every (GhostNGram.checkLocal c3422M c3422S 1) c3422tl.values = true := by
  decide +kernel
theorem c3422tr_closed : every (GhostNGram.checkLocal c3422M c3422S 1) c3422tr.values = true := by
  decide +kernel
theorem c3422t_closed : every (GhostNGram.checkLocal c3422M c3422S 1) c3422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c3422tl c3422tr (by decide +kernel) c3422tl_closed c3422tr_closed
noncomputable def c3422 : VerifiedNonhalting4 := ⟨c3422M,
  GhostNGram.check_neverHalts c3422M c3422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3422t_closed)⟩
noncomputable def c3423M : Machine 4 := unpackMachine4 17576315217
noncomputable def c3423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffdf0f7cfd0ff7c0100c0cf03fc00c1
noncomputable def c3423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffffe30fbc3ef3f83f3
noncomputable def c3423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3423tl c3423tr
noncomputable def c3423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3423t⟩
theorem c3423tl_closed : every (GhostNGram.checkLocal c3423M c3423S 1) c3423tl.values = true := by
  decide +kernel
theorem c3423tr_closed : every (GhostNGram.checkLocal c3423M c3423S 1) c3423tr.values = true := by
  decide +kernel
theorem c3423t_closed : every (GhostNGram.checkLocal c3423M c3423S 1) c3423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3423tl c3423tr (by decide +kernel) c3423tl_closed c3423tr_closed
noncomputable def c3423 : VerifiedNonhalting4 := ⟨c3423M,
  GhostNGram.check_neverHalts c3423M c3423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3423t_closed)⟩
noncomputable def c3424M : Machine 4 := unpackMachine4 17579515217
noncomputable def c3424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccbcfd0ff7c323fc00c100c3c3033c0cfd
noncomputable def c3424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33fc3ff3fffffe33fbcfe3ff83f3
noncomputable def c3424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3424tl c3424tr
noncomputable def c3424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3424t⟩
theorem c3424tl_closed : every (GhostNGram.checkLocal c3424M c3424S 1) c3424tl.values = true := by
  decide +kernel
theorem c3424tr_closed : every (GhostNGram.checkLocal c3424M c3424S 1) c3424tr.values = true := by
  decide +kernel
theorem c3424t_closed : every (GhostNGram.checkLocal c3424M c3424S 1) c3424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3424tl c3424tr (by decide +kernel) c3424tl_closed c3424tr_closed
noncomputable def c3424 : VerifiedNonhalting4 := ⟨c3424M,
  GhostNGram.check_neverHalts c3424M c3424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3424t_closed)⟩
noncomputable def c3425M : Machine 4 := unpackMachine4 17582715217
noncomputable def c3425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332f0fbcfd0ff7c323fc00c100c3c3033c0cfd
noncomputable def c3425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff0cc3f3f3f8ffefffbc3f
noncomputable def c3425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3425tl c3425tr
noncomputable def c3425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3425t⟩
theorem c3425tl_closed : every (GhostNGram.checkLocal c3425M c3425S 1) c3425tl.values = true := by
  decide +kernel
theorem c3425tr_closed : every (GhostNGram.checkLocal c3425M c3425S 1) c3425tr.values = true := by
  decide +kernel
theorem c3425t_closed : every (GhostNGram.checkLocal c3425M c3425S 1) c3425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3425tl c3425tr (by decide +kernel) c3425tl_closed c3425tr_closed
noncomputable def c3425 : VerifiedNonhalting4 := ⟨c3425M,
  GhostNGram.check_neverHalts c3425M c3425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3425t_closed)⟩
noncomputable def c3426M : Machine 4 := unpackMachine4 17592315217
noncomputable def c3426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc83fd3ff40c100c0cf03fc0cfd
noncomputable def c3426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0fffffe33fbcfe3ff83f3
noncomputable def c3426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3426tl c3426tr
noncomputable def c3426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3426t⟩
theorem c3426tl_closed : every (GhostNGram.checkLocal c3426M c3426S 1) c3426tl.values = true := by
  decide +kernel
theorem c3426tr_closed : every (GhostNGram.checkLocal c3426M c3426S 1) c3426tr.values = true := by
  decide +kernel
theorem c3426t_closed : every (GhostNGram.checkLocal c3426M c3426S 1) c3426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3426tl c3426tr (by decide +kernel) c3426tl_closed c3426tr_closed
noncomputable def c3426 : VerifiedNonhalting4 := ⟨c3426M,
  GhostNGram.check_neverHalts c3426M c3426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3426t_closed)⟩
noncomputable def c3427M : Machine 4 := unpackMachine4 17598715217
noncomputable def c3427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffff3fbffe0fcc3fd0cc8ff000c0cf00307c3e
noncomputable def c3427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3427t⟩
theorem c3427t_closed : every (GhostNGram.checkLocal c3427M c3427S 1) c3427t.values = true := by
  decide +kernel
noncomputable def c3427 : VerifiedNonhalting4 := ⟨c3427M,
  GhostNGram.check_neverHalts c3427M c3427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3427t_closed)⟩
noncomputable def c3428M : Machine 4 := unpackMachine4 21377915397
noncomputable def c3428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd0cc8fcc03043c13fc0ccc00c00f033c03cc
noncomputable def c3428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0fc33f33cc3f33fcff3f
noncomputable def c3428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c3428tl c3428tr
noncomputable def c3428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3428t⟩
theorem c3428tl_closed : every (GhostNGram.checkLocal c3428M c3428S 1) c3428tl.values = true := by
  decide +kernel
theorem c3428tr_closed : every (GhostNGram.checkLocal c3428M c3428S 1) c3428tr.values = true := by
  decide +kernel
theorem c3428t_closed : every (GhostNGram.checkLocal c3428M c3428S 1) c3428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c3428tl c3428tr (by decide +kernel) c3428tl_closed c3428tr_closed
noncomputable def c3428 : VerifiedNonhalting4 := ⟨c3428M,
  GhostNGram.check_neverHalts c3428M c3428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3428t_closed)⟩
noncomputable def c3429M : Machine 4 := unpackMachine4 21377915437
noncomputable def c3429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc0fc0ff000c3c3033c3c3c
noncomputable def c3429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccff0ffcfff0ff43320f04cfdf3f43f3
noncomputable def c3429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3429tl c3429tr
noncomputable def c3429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3429t⟩
theorem c3429tl_closed : every (GhostNGram.checkLocal c3429M c3429S 1) c3429tl.values = true := by
  decide +kernel
theorem c3429tr_closed : every (GhostNGram.checkLocal c3429M c3429S 1) c3429tr.values = true := by
  decide +kernel
theorem c3429t_closed : every (GhostNGram.checkLocal c3429M c3429S 1) c3429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3429tl c3429tr (by decide +kernel) c3429tl_closed c3429tr_closed
noncomputable def c3429 : VerifiedNonhalting4 := ⟨c3429M,
  GhostNGram.check_neverHalts c3429M c3429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3429t_closed)⟩
noncomputable def c3430M : Machine 4 := unpackMachine4 23947515217
noncomputable def c3430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccff033833200383ce0ff40c103f4cf000c0c303fc0032
noncomputable def c3430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3430t⟩
theorem c3430t_closed : every (GhostNGram.checkLocal c3430M c3430S 1) c3430t.values = true := by
  decide +kernel
noncomputable def c3430 : VerifiedNonhalting4 := ⟨c3430M,
  GhostNGram.check_neverHalts c3430M c3430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3430t_closed)⟩
noncomputable def c3431M : Machine 4 := unpackMachine4 23979515217
noncomputable def c3431tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03e3c3f803fdfc0c8033200304f0fd000c3f0300c3c3f0fd
noncomputable def c3431tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fffcffffffe03fcc33ff03ff83ffe0cff8f3fefcff8fffe
noncomputable def c3431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c3431tl c3431tr
noncomputable def c3431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3431t⟩
theorem c3431tl_closed : every (GhostNGram.checkLocal c3431M c3431S 2) c3431tl.values = true := by
  decide +kernel
theorem c3431tr_closed : every (GhostNGram.checkLocal c3431M c3431S 2) c3431tr.values = true := by
  decide +kernel
theorem c3431t_closed : every (GhostNGram.checkLocal c3431M c3431S 2) c3431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c3431tl c3431tr (by decide +kernel) c3431tl_closed c3431tr_closed
noncomputable def c3431 : VerifiedNonhalting4 := ⟨c3431M,
  GhostNGram.check_neverHalts c3431M c3431S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3431t_closed)⟩
noncomputable def c3432M : Machine 4 := unpackMachine4 1153915237
noncomputable def c3432tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x32013bf001ce971efc0073a5c7e28000d531ef78e77c443e28000d53007c0073a5c01de39df1100038e77c24c51e000e6c3145000050c000000006028a50000180000e000e640ef78e77c44
noncomputable def c3432tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1efc0e778d301f039de34cefc0e778d37bdf3bc5f88077cef17e23bdf3bc5f880000e774837e2801b1ea80004ee93823e2801b1ea9f8a0073bbdc514000d8a4f8a0073bbd00000190e08003cef17e2
noncomputable def c3432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 474013) c3432tl c3432tr
noncomputable def c3432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1cee01cc0018000), (unpackWindows 11 3 5 0xf7e0efc00f87e287c51ef79def01df8a280038000), c3432t⟩
theorem c3432tl_closed : every (GhostNGram.checkLocal c3432M c3432S 2) c3432tl.values = true := by
  decide +kernel
theorem c3432tr_closed : every (GhostNGram.checkLocal c3432M c3432S 2) c3432tr.values = true := by
  decide +kernel
theorem c3432t_closed : every (GhostNGram.checkLocal c3432M c3432S 2) c3432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 474013) c3432tl c3432tr (by decide +kernel) c3432tl_closed c3432tr_closed
noncomputable def c3432 : VerifiedNonhalting4 := ⟨c3432M,
  GhostNGram.check_neverHalts c3432M c3432S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3432t_closed)⟩
noncomputable def c3433M : Machine 4 := unpackMachine4 1157115257
noncomputable def c3433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f4fcc030403d0330ccc00c0cf03fc03cc
noncomputable def c3433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc0f333cc3f30cc83f2c3f43fdcff43ce
noncomputable def c3433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3433tl c3433tr
noncomputable def c3433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3433t⟩
theorem c3433tl_closed : every (GhostNGram.checkLocal c3433M c3433S 1) c3433tl.values = true := by
  decide +kernel
theorem c3433tr_closed : every (GhostNGram.checkLocal c3433M c3433S 1) c3433tr.values = true := by
  decide +kernel
theorem c3433t_closed : every (GhostNGram.checkLocal c3433M c3433S 1) c3433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3433tl c3433tr (by decide +kernel) c3433tl_closed c3433tr_closed
noncomputable def c3433 : VerifiedNonhalting4 := ⟨c3433M,
  GhostNGram.check_neverHalts c3433M c3433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3433t_closed)⟩
noncomputable def c3434M : Machine 4 := unpackMachine4 1160315257
noncomputable def c3434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1c0f4ccc00c0cf03fc0fcc
noncomputable def c3434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc3f20ff73fd0cc83ce
noncomputable def c3434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3434tl c3434tr
noncomputable def c3434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3434t⟩
theorem c3434tl_closed : every (GhostNGram.checkLocal c3434M c3434S 1) c3434tl.values = true := by
  decide +kernel
theorem c3434tr_closed : every (GhostNGram.checkLocal c3434M c3434S 1) c3434tr.values = true := by
  decide +kernel
theorem c3434t_closed : every (GhostNGram.checkLocal c3434M c3434S 1) c3434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3434tl c3434tr (by decide +kernel) c3434tl_closed c3434tr_closed
noncomputable def c3434 : VerifiedNonhalting4 := ⟨c3434M,
  GhostNGram.check_neverHalts c3434M c3434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3434t_closed)⟩
noncomputable def c3435M : Machine 4 := unpackMachine4 1163515257
noncomputable def c3435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40c1c0f40fd3fc0ccc00c0c3033c0fcc
noncomputable def c3435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3ce33cc3f30fc800ecff40320cc80ce
noncomputable def c3435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3435tl c3435tr
noncomputable def c3435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3435t⟩
theorem c3435tl_closed : every (GhostNGram.checkLocal c3435M c3435S 1) c3435tl.values = true := by
  decide +kernel
theorem c3435tr_closed : every (GhostNGram.checkLocal c3435M c3435S 1) c3435tr.values = true := by
  decide +kernel
theorem c3435t_closed : every (GhostNGram.checkLocal c3435M c3435S 1) c3435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3435tl c3435tr (by decide +kernel) c3435tl_closed c3435tr_closed
noncomputable def c3435 : VerifiedNonhalting4 := ⟨c3435M,
  GhostNGram.check_neverHalts c3435M c3435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3435t_closed)⟩
noncomputable def c3436M : Machine 4 := unpackMachine4 1173115257
noncomputable def c3436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333d3f300c1c0f4ff000c033033c0ccc
noncomputable def c3436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc3f20ff73fd0cc83ce
noncomputable def c3436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3436tl c3436tr
noncomputable def c3436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3436t⟩
theorem c3436tl_closed : every (GhostNGram.checkLocal c3436M c3436S 1) c3436tl.values = true := by
  decide +kernel
theorem c3436tr_closed : every (GhostNGram.checkLocal c3436M c3436S 1) c3436tr.values = true := by
  decide +kernel
theorem c3436t_closed : every (GhostNGram.checkLocal c3436M c3436S 1) c3436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3436tl c3436tr (by decide +kernel) c3436tl_closed c3436tr_closed
noncomputable def c3436 : VerifiedNonhalting4 := ⟨c3436M,
  GhostNGram.check_neverHalts c3436M c3436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3436t_closed)⟩
noncomputable def c3437M : Machine 4 := unpackMachine4 1176315257
noncomputable def c3437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303dccf4fcc0c040c133c0ff000c0c303cc0ccc
noncomputable def c3437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3ce33cc3f300c8332c3f43fdcff43f2
noncomputable def c3437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3437tl c3437tr
noncomputable def c3437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3437t⟩
theorem c3437tl_closed : every (GhostNGram.checkLocal c3437M c3437S 1) c3437tl.values = true := by
  decide +kernel
theorem c3437tr_closed : every (GhostNGram.checkLocal c3437M c3437S 1) c3437tr.values = true := by
  decide +kernel
theorem c3437t_closed : every (GhostNGram.checkLocal c3437M c3437S 1) c3437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3437tl c3437tr (by decide +kernel) c3437tl_closed c3437tr_closed
noncomputable def c3437 : VerifiedNonhalting4 := ⟨c3437M,
  GhostNGram.check_neverHalts c3437M c3437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3437t_closed)⟩
noncomputable def c3438M : Machine 4 := unpackMachine4 1179515257
noncomputable def c3438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcccf30fcc3f2cff43320f3b0fd030703d333003033c0ff03f303fd
noncomputable def c3438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3438t⟩
theorem c3438t_closed : every (GhostNGram.checkLocal c3438M c3438S 1) c3438t.values = true := by
  decide +kernel
noncomputable def c3438 : VerifiedNonhalting4 := ⟨c3438M,
  GhostNGram.check_neverHalts c3438M c3438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3438t_closed)⟩
noncomputable def c3439M : Machine 4 := unpackMachine4 1189115257
noncomputable def c3439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcccf30fcc3f2cff43320ffb0fd030703d333003033c0ff03f303fd
noncomputable def c3439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3439t⟩
theorem c3439t_closed : every (GhostNGram.checkLocal c3439M c3439S 1) c3439t.values = true := by
  decide +kernel
noncomputable def c3439 : VerifiedNonhalting4 := ⟨c3439M,
  GhostNGram.check_neverHalts c3439M c3439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3439t_closed)⟩
noncomputable def c3440M : Machine 4 := unpackMachine4 1205115257
noncomputable def c3440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d3f300c10f04ff000c0cf00fc0ccc
noncomputable def c3440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc3f20ff73fd0cc83fe
noncomputable def c3440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3440tl c3440tr
noncomputable def c3440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3440t⟩
theorem c3440tl_closed : every (GhostNGram.checkLocal c3440M c3440S 1) c3440tl.values = true := by
  decide +kernel
theorem c3440tr_closed : every (GhostNGram.checkLocal c3440M c3440S 1) c3440tr.values = true := by
  decide +kernel
theorem c3440t_closed : every (GhostNGram.checkLocal c3440M c3440S 1) c3440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3440tl c3440tr (by decide +kernel) c3440tl_closed c3440tr_closed
noncomputable def c3440 : VerifiedNonhalting4 := ⟨c3440M,
  GhostNGram.check_neverHalts c3440M c3440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3440t_closed)⟩
noncomputable def c3441M : Machine 4 := unpackMachine4 1208315257
noncomputable def c3441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f40c10f04ccc00c0cf03fc0fcc
noncomputable def c3441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc3f20ff73fd0cc83fe
noncomputable def c3441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3441tl c3441tr
noncomputable def c3441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3441t⟩
theorem c3441tl_closed : every (GhostNGram.checkLocal c3441M c3441S 1) c3441tl.values = true := by
  decide +kernel
theorem c3441tr_closed : every (GhostNGram.checkLocal c3441M c3441S 1) c3441tr.values = true := by
  decide +kernel
theorem c3441t_closed : every (GhostNGram.checkLocal c3441M c3441S 1) c3441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3441tl c3441tr (by decide +kernel) c3441tl_closed c3441tr_closed
noncomputable def c3441 : VerifiedNonhalting4 := ⟨c3441M,
  GhostNGram.check_neverHalts c3441M c3441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3441t_closed)⟩
noncomputable def c3442M : Machine 4 := unpackMachine4 1211515257
noncomputable def c3442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcccf30fcc3f2cff43320ffb0fd030703d333003033c0ff03f303fd
noncomputable def c3442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3442t⟩
theorem c3442t_closed : every (GhostNGram.checkLocal c3442M c3442S 1) c3442t.values = true := by
  decide +kernel
noncomputable def c3442 : VerifiedNonhalting4 := ⟨c3442M,
  GhostNGram.check_neverHalts c3442M c3442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3442t_closed)⟩
noncomputable def c3443M : Machine 4 := unpackMachine4 1214715257
noncomputable def c3443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcccf30fcc3f2cff43320ffb0fd030703d333003033c0ff03f303fd
noncomputable def c3443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3443t⟩
theorem c3443t_closed : every (GhostNGram.checkLocal c3443M c3443S 1) c3443t.values = true := by
  decide +kernel
noncomputable def c3443 : VerifiedNonhalting4 := ⟨c3443M,
  GhostNGram.check_neverHalts c3443M c3443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3443t_closed)⟩
noncomputable def c3444M : Machine 4 := unpackMachine4 1157115277
noncomputable def c3444tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccc003000ccc033330f0000c030300c3c0000c
noncomputable def c3444tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f33f3cc03f3333cc30f33c3cc0cf30f3cc
noncomputable def c3444tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197580) c3444tlll c3444tllr
noncomputable def c3444tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300fd0030700c1003f4ffccf3f303fcccff33ffcc
noncomputable def c3444tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0ccb033230cc80032c0ff4c3fdf0ff40332
noncomputable def c3444tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c3444tlrl c3444tlrr
noncomputable def c3444tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53196) c3444tll c3444tlr
noncomputable def c3444trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xce3ffcbfff2000383ff2c3fc8cff2f3fcb3ff2
noncomputable def c3444trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f3bc3ce03f3b03ce3033bc0ce00f38c3ce
noncomputable def c3444trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c3444trll c3444trlr
noncomputable def c3444trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fcc03f3c0fccffcef3f383fcecff3bffce
noncomputable def c3444trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcf3ff33ffcfcff303fcf0ff333fcc3ff3
noncomputable def c3444trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246771) c3444trrl c3444trrr
noncomputable def c3444tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53198) c3444trl c3444trr
noncomputable def c3444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c3444tl c3444tr
noncomputable def c3444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3444t⟩
theorem c3444tlll_closed : every (GhostNGram.checkLocal c3444M c3444S 2) c3444tlll.values = true := by
  decide +kernel
theorem c3444tllr_closed : every (GhostNGram.checkLocal c3444M c3444S 2) c3444tllr.values = true := by
  decide +kernel
theorem c3444tll_closed : every (GhostNGram.checkLocal c3444M c3444S 2) c3444tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197580) c3444tlll c3444tllr (by decide +kernel) c3444tlll_closed c3444tllr_closed
theorem c3444tlrl_closed : every (GhostNGram.checkLocal c3444M c3444S 2) c3444tlrl.values = true := by
  decide +kernel
theorem c3444tlrr_closed : every (GhostNGram.checkLocal c3444M c3444S 2) c3444tlrr.values = true := by
  decide +kernel
theorem c3444tlr_closed : every (GhostNGram.checkLocal c3444M c3444S 2) c3444tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c3444tlrl c3444tlrr (by decide +kernel) c3444tlrl_closed c3444tlrr_closed
theorem c3444tl_closed : every (GhostNGram.checkLocal c3444M c3444S 2) c3444tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53196) c3444tll c3444tlr (by decide +kernel) c3444tll_closed c3444tlr_closed
theorem c3444trll_closed : every (GhostNGram.checkLocal c3444M c3444S 2) c3444trll.values = true := by
  decide +kernel
theorem c3444trlr_closed : every (GhostNGram.checkLocal c3444M c3444S 2) c3444trlr.values = true := by
  decide +kernel
theorem c3444trl_closed : every (GhostNGram.checkLocal c3444M c3444S 2) c3444trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c3444trll c3444trlr (by decide +kernel) c3444trll_closed c3444trlr_closed
theorem c3444trrl_closed : every (GhostNGram.checkLocal c3444M c3444S 2) c3444trrl.values = true := by
  decide +kernel
theorem c3444trrr_closed : every (GhostNGram.checkLocal c3444M c3444S 2) c3444trrr.values = true := by
  decide +kernel
theorem c3444trr_closed : every (GhostNGram.checkLocal c3444M c3444S 2) c3444trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246771) c3444trrl c3444trrr (by decide +kernel) c3444trrl_closed c3444trrr_closed
theorem c3444tr_closed : every (GhostNGram.checkLocal c3444M c3444S 2) c3444tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53198) c3444trl c3444trr (by decide +kernel) c3444trl_closed c3444trr_closed
theorem c3444t_closed : every (GhostNGram.checkLocal c3444M c3444S 2) c3444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c3444tl c3444tr (by decide +kernel) c3444tl_closed c3444tr_closed
noncomputable def c3444 : VerifiedNonhalting4 := ⟨c3444M,
  GhostNGram.check_neverHalts c3444M c3444S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3444t_closed)⟩
noncomputable def c3445M : Machine 4 := unpackMachine4 1160315277
noncomputable def c3445tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x307003dfff303fcc3ff3300013cf33f0cc0cf3030f0000c330303c333f3cc
noncomputable def c3445tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc833f2300c8cffdf3ff7c03203ff4c3fdf0ff403fd303f7c0fdc0ff70ffd
noncomputable def c3445tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c3445tll c3445tlr
noncomputable def c3445trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3f383fce03f38c3cef0f38cfce3033bfff2f00383ff2fcfc80ff23ffcbc0ce
noncomputable def c3445trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffcffff3f3fcc0ff333fcc3ff33cfcfc3f30cfcfc0f3fff38c0f330fcff3f3
noncomputable def c3445tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65486) c3445trl c3445trr
noncomputable def c3445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c3445tl c3445tr
noncomputable def c3445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c3445t⟩
theorem c3445tll_closed : every (GhostNGram.checkLocal c3445M c3445S 2) c3445tll.values = true := by
  decide +kernel
theorem c3445tlr_closed : every (GhostNGram.checkLocal c3445M c3445S 2) c3445tlr.values = true := by
  decide +kernel
theorem c3445tl_closed : every (GhostNGram.checkLocal c3445M c3445S 2) c3445tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c3445tll c3445tlr (by decide +kernel) c3445tll_closed c3445tlr_closed
theorem c3445trl_closed : every (GhostNGram.checkLocal c3445M c3445S 2) c3445trl.values = true := by
  decide +kernel
theorem c3445trr_closed : every (GhostNGram.checkLocal c3445M c3445S 2) c3445trr.values = true := by
  decide +kernel
theorem c3445tr_closed : every (GhostNGram.checkLocal c3445M c3445S 2) c3445tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65486) c3445trl c3445trr (by decide +kernel) c3445trl_closed c3445trr_closed
theorem c3445t_closed : every (GhostNGram.checkLocal c3445M c3445S 2) c3445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c3445tl c3445tr (by decide +kernel) c3445tl_closed c3445tr_closed
noncomputable def c3445 : VerifiedNonhalting4 := ⟨c3445M,
  GhostNGram.check_neverHalts c3445M c3445S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3445t_closed)⟩
noncomputable def c3446M : Machine 4 := unpackMachine4 1163515277
noncomputable def c3446tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfd0030700c13ff303fcccff33ffcc3cf3033ccccf3030f0000c03030cc3c3f3cc
noncomputable def c3446tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ff2f3fc83ff2c3fcbc33203fc8cff2c0cc8003200cc8c3fd00ff703fdf0ff4c332
noncomputable def c3446tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c3446tll c3446tlr
noncomputable def c3446trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cfcec3f38cfcef0f3b03ce30f380fcef033b00ce3033b000efffc8000e0033803ce
noncomputable def c3446trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff3cffccfff3f3fcf0ff333fcc3ff3f0fcf03f330fcfffcecff38ffce00fcc0ff3
noncomputable def c3446tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16334) c3446trl c3446trr
noncomputable def c3446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65522) c3446tl c3446tr
noncomputable def c3446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3446t⟩
theorem c3446tll_closed : every (GhostNGram.checkLocal c3446M c3446S 2) c3446tll.values = true := by
  decide +kernel
theorem c3446tlr_closed : every (GhostNGram.checkLocal c3446M c3446S 2) c3446tlr.values = true := by
  decide +kernel
theorem c3446tl_closed : every (GhostNGram.checkLocal c3446M c3446S 2) c3446tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c3446tll c3446tlr (by decide +kernel) c3446tll_closed c3446tlr_closed
theorem c3446trl_closed : every (GhostNGram.checkLocal c3446M c3446S 2) c3446trl.values = true := by
  decide +kernel
theorem c3446trr_closed : every (GhostNGram.checkLocal c3446M c3446S 2) c3446trr.values = true := by
  decide +kernel
theorem c3446tr_closed : every (GhostNGram.checkLocal c3446M c3446S 2) c3446tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16334) c3446trl c3446trr (by decide +kernel) c3446trl_closed c3446trr_closed
theorem c3446t_closed : every (GhostNGram.checkLocal c3446M c3446S 2) c3446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65522) c3446tl c3446tr (by decide +kernel) c3446tl_closed c3446tr_closed
noncomputable def c3446 : VerifiedNonhalting4 := ⟨c3446M,
  GhostNGram.check_neverHalts c3446M c3446S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3446t_closed)⟩
noncomputable def c3447M : Machine 4 := unpackMachine4 1173115277
noncomputable def c3447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304ccc3f30cf000c0c303cc0ff0
noncomputable def c3447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf0cecf3b00e0ff43320fcb30e
noncomputable def c3447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3447tl c3447tr
noncomputable def c3447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3447t⟩
theorem c3447tl_closed : every (GhostNGram.checkLocal c3447M c3447S 1) c3447tl.values = true := by
  decide +kernel
theorem c3447tr_closed : every (GhostNGram.checkLocal c3447M c3447S 1) c3447tr.values = true := by
  decide +kernel
theorem c3447t_closed : every (GhostNGram.checkLocal c3447M c3447S 1) c3447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3447tl c3447tr (by decide +kernel) c3447tl_closed c3447tr_closed
noncomputable def c3447 : VerifiedNonhalting4 := ⟨c3447M,
  GhostNGram.check_neverHalts c3447M c3447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3447t_closed)⟩
noncomputable def c3448M : Machine 4 := unpackMachine4 1176315277
noncomputable def c3448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf010304fcc0004c0133c0ff000c0c303cc0ccc
noncomputable def c3448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf30ec33b3ce0fc800e0ff40320ccb00e
noncomputable def c3448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3448tl c3448tr
noncomputable def c3448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3448t⟩
theorem c3448tl_closed : every (GhostNGram.checkLocal c3448M c3448S 1) c3448tl.values = true := by
  decide +kernel
theorem c3448tr_closed : every (GhostNGram.checkLocal c3448M c3448S 1) c3448tr.values = true := by
  decide +kernel
theorem c3448t_closed : every (GhostNGram.checkLocal c3448M c3448S 1) c3448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3448tl c3448tr (by decide +kernel) c3448tl_closed c3448tr_closed
noncomputable def c3448 : VerifiedNonhalting4 := ⟨c3448M,
  GhostNGram.check_neverHalts c3448M c3448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3448t_closed)⟩
noncomputable def c3449M : Machine 4 := unpackMachine4 1182715277
noncomputable def c3449tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc30330cccc33300cccfc33ff0cf0303cf00c3c330f0cccc00030cc0c33c30cfcc33cf0
noncomputable def c3449tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30cc8cc3200cc8cffd00ff4c3fd300c8c0fdcff3000c1ccf3330cccf33033cc0ff30ccfd
noncomputable def c3449tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212748) c3449tll c3449tlr
noncomputable def c3449trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f38ccce30f38c0ce33c3800ce03338cc0e33fc8c00e30fc8c0f2033c8ccf203fc8c30e
noncomputable def c3449trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ff303fcc3ff30cfcc3f33cfccf33f3ccccc03330cccc3c330c0cf3033cf0cc0f33
noncomputable def c3449tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53198) c3449trl c3449trr
noncomputable def c3449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c3449tl c3449tr
noncomputable def c3449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c3449t⟩
theorem c3449tll_closed : every (GhostNGram.checkLocal c3449M c3449S 2) c3449tll.values = true := by
  decide +kernel
theorem c3449tlr_closed : every (GhostNGram.checkLocal c3449M c3449S 2) c3449tlr.values = true := by
  decide +kernel
theorem c3449tl_closed : every (GhostNGram.checkLocal c3449M c3449S 2) c3449tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212748) c3449tll c3449tlr (by decide +kernel) c3449tll_closed c3449tlr_closed
theorem c3449trl_closed : every (GhostNGram.checkLocal c3449M c3449S 2) c3449trl.values = true := by
  decide +kernel
theorem c3449trr_closed : every (GhostNGram.checkLocal c3449M c3449S 2) c3449trr.values = true := by
  decide +kernel
theorem c3449tr_closed : every (GhostNGram.checkLocal c3449M c3449S 2) c3449tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53198) c3449trl c3449trr (by decide +kernel) c3449trl_closed c3449trr_closed
theorem c3449t_closed : every (GhostNGram.checkLocal c3449M c3449S 2) c3449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c3449tl c3449tr (by decide +kernel) c3449tl_closed c3449tr_closed
noncomputable def c3449 : VerifiedNonhalting4 := ⟨c3449M,
  GhostNGram.check_neverHalts c3449M c3449S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3449t_closed)⟩
noncomputable def c3450M : Machine 4 := unpackMachine4 1189115277
noncomputable def c3450tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc1303f733cc0ff333fcccc03330cc000c330300c3c033cc
noncomputable def c3450tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f303fcc0ffe33ff833f3300f8c0fe300c8033203fc8c3fe
noncomputable def c3450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c3450tl c3450tr
noncomputable def c3450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c3450t⟩
theorem c3450tl_closed : every (GhostNGram.checkLocal c3450M c3450S 2) c3450tl.values = true := by
  decide +kernel
theorem c3450tr_closed : every (GhostNGram.checkLocal c3450M c3450S 2) c3450tr.values = true := by
  decide +kernel
theorem c3450t_closed : every (GhostNGram.checkLocal c3450M c3450S 2) c3450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c3450tl c3450tr (by decide +kernel) c3450tl_closed c3450tr_closed
noncomputable def c3450 : VerifiedNonhalting4 := ⟨c3450M,
  GhostNGram.check_neverHalts c3450M c3450S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3450t_closed)⟩
noncomputable def c3451M : Machine 4 := unpackMachine4 1205115277
noncomputable def c3451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe0fcf03e0cc83f2c3f8fcc0304ff000c0cf033303fd
noncomputable def c3451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3451t⟩
theorem c3451t_closed : every (GhostNGram.checkLocal c3451M c3451S 1) c3451t.values = true := by
  decide +kernel
noncomputable def c3451 : VerifiedNonhalting4 := ⟨c3451M,
  GhostNGram.check_neverHalts c3451M c3451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3451t_closed)⟩
noncomputable def c3452M : Machine 4 := unpackMachine4 1208315277
noncomputable def c3452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f040c13304ccc00c0cf03fc0fcc
noncomputable def c3452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf0fecff833e0cc83f2c0fb33e
noncomputable def c3452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3452tl c3452tr
noncomputable def c3452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3452t⟩
theorem c3452tl_closed : every (GhostNGram.checkLocal c3452M c3452S 1) c3452tl.values = true := by
  decide +kernel
theorem c3452tr_closed : every (GhostNGram.checkLocal c3452M c3452S 1) c3452tr.values = true := by
  decide +kernel
theorem c3452t_closed : every (GhostNGram.checkLocal c3452M c3452S 1) c3452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3452tl c3452tr (by decide +kernel) c3452tl_closed c3452tr_closed
noncomputable def c3452 : VerifiedNonhalting4 := ⟨c3452M,
  GhostNGram.check_neverHalts c3452M c3452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3452t_closed)⟩
noncomputable def c3453M : Machine 4 := unpackMachine4 1211515277
noncomputable def c3453tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3033cc3cf33f3ccfc030f0cc000c330300c3c3f0cc
noncomputable def c3453tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f200cc8f0f2fc3c803fdfff3000c1f03f7c032
noncomputable def c3453tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65484) c3453tll c3453tlr
noncomputable def c3453trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3fef00f8c0fef03f8fff2fcfc80ff20ffcbfff2
noncomputable def c3453trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3ffff8f3f3fcfcc3ffe03ff8cffef3ff8fffe
noncomputable def c3453tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246782) c3453trl c3453trr
noncomputable def c3453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c3453tl c3453tr
noncomputable def c3453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c3453t⟩
theorem c3453tll_closed : every (GhostNGram.checkLocal c3453M c3453S 2) c3453tll.values = true := by
  decide +kernel
theorem c3453tlr_closed : every (GhostNGram.checkLocal c3453M c3453S 2) c3453tlr.values = true := by
  decide +kernel
theorem c3453tl_closed : every (GhostNGram.checkLocal c3453M c3453S 2) c3453tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65484) c3453tll c3453tlr (by decide +kernel) c3453tll_closed c3453tlr_closed
theorem c3453trl_closed : every (GhostNGram.checkLocal c3453M c3453S 2) c3453trl.values = true := by
  decide +kernel
theorem c3453trr_closed : every (GhostNGram.checkLocal c3453M c3453S 2) c3453trr.values = true := by
  decide +kernel
theorem c3453tr_closed : every (GhostNGram.checkLocal c3453M c3453S 2) c3453tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246782) c3453trl c3453trr (by decide +kernel) c3453trl_closed c3453trr_closed
theorem c3453t_closed : every (GhostNGram.checkLocal c3453M c3453S 2) c3453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c3453tl c3453tr (by decide +kernel) c3453tl_closed c3453tr_closed
noncomputable def c3453 : VerifiedNonhalting4 := ⟨c3453M,
  GhostNGram.check_neverHalts c3453M c3453S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3453t_closed)⟩
noncomputable def c3454M : Machine 4 := unpackMachine4 1214715277
noncomputable def c3454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcccf30fcc3fec0fb0fecff833203043fd333003033c0ff03f303f2
noncomputable def c3454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3454t⟩
theorem c3454t_closed : every (GhostNGram.checkLocal c3454M c3454S 1) c3454t.values = true := by
  decide +kernel
noncomputable def c3454 : VerifiedNonhalting4 := ⟨c3454M,
  GhostNGram.check_neverHalts c3454M c3454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3454t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part135
