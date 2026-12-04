import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def c3463M : Machine 4 := unpackMachine4 5941595217
noncomputable def c3463tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xb3a4d00000201976ce00095cc8ef6ce00095cc83d9c90000020101ece00095cc874ace00095cc8000000000018000000ae751180000f600095cb83f6ce00095cc8
noncomputable def c3463tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xef7b6012b9d3974bb6012b9d393f7b6012b9d39977b6012b9d39000f6012b9d39b3a56012b9d3900000cea23201000ed0000058d000edae75158d01fb6012b9d39
noncomputable def c3463tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 12801) c3463tlll c3463tllr
noncomputable def c3463tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x1ece00004aa6000000006438200000d4464382000002573a89e3f7ad000955e5977ad000955e5b3a4d000955e501fad000955e574bad000955e5ef7ad000955e5
noncomputable def c3463tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x1fbd2573aedaed9d22573aeda000fd2573aedab3a5d2573aeda3d9d22573aeda959d200004ab6ed9d200004ab6000072573aeda959d22573aeda
noncomputable def c3463tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1083920896510646) c3463tlrl c3463tlrr
noncomputable def c3463tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 30084406617) c3463tll c3463tlr
noncomputable def c3463trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xf6ae75172f000070000369300007cea23693000f60000072f01ece00000483959d2000006933f7bd2573aeda977bd2573aedaef7bd2573aedaed9d200000693
noncomputable def c3463trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x959d2012abb37000070000bb3700007cea2bb373d9d2012abb37977b60009572f01fb60009572f74bb60009572f3f7b60009572fef7b60009572f
noncomputable def c3463trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3160365786027823) c3463trll c3463trlr
noncomputable def c3463trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x3f6ce00004957ef7bd012abb3701ece2573a94774ace0000495774bbd012abb373f7bd012abb37000fd012abb37b3a5d012abb3701fbd012abb37977bd012abb37
noncomputable def c3463trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xef7bd012b96eb74bbd012b96eb3f7bd012b96eb977bd012b96ebb3a5d012b96ebef6ce000049573d9d2012b96eb000fd012b96eb01fbd012b96eb
noncomputable def c3463trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2663901925755223) c3463trrl c3463trrr
noncomputable def c3463tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 4180145659886391) c3463trl c3463trr
noncomputable def c3463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2053600586215130) c3463tl c3463tr
noncomputable def c3463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 4 5 0x2573a012b900095ae75100004cea230000300000), (unpackWindows 24 4 5 0xef7bd977bd3f7bd74bbd01fbdb3a5d000fdef7b6977b63f7b674bb601fb6b3a56000f6ed9d2959d23d9d2ef6ce976ce3f6ce74ace01ece0000700000), c3463t⟩
theorem c3463tlll_closed : every (GhostNGram.checkLocal c3463M c3463S 3) c3463tlll.values = true := by
  decide +kernel
theorem c3463tllr_closed : every (GhostNGram.checkLocal c3463M c3463S 3) c3463tllr.values = true := by
  decide +kernel
theorem c3463tll_closed : every (GhostNGram.checkLocal c3463M c3463S 3) c3463tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 12801) c3463tlll c3463tllr (by decide +kernel) c3463tlll_closed c3463tllr_closed
theorem c3463tlrl_closed : every (GhostNGram.checkLocal c3463M c3463S 3) c3463tlrl.values = true := by
  decide +kernel
theorem c3463tlrr_closed : every (GhostNGram.checkLocal c3463M c3463S 3) c3463tlrr.values = true := by
  decide +kernel
theorem c3463tlr_closed : every (GhostNGram.checkLocal c3463M c3463S 3) c3463tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1083920896510646) c3463tlrl c3463tlrr (by decide +kernel) c3463tlrl_closed c3463tlrr_closed
theorem c3463tl_closed : every (GhostNGram.checkLocal c3463M c3463S 3) c3463tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 30084406617) c3463tll c3463tlr (by decide +kernel) c3463tll_closed c3463tlr_closed
theorem c3463trll_closed : every (GhostNGram.checkLocal c3463M c3463S 3) c3463trll.values = true := by
  decide +kernel
theorem c3463trlr_closed : every (GhostNGram.checkLocal c3463M c3463S 3) c3463trlr.values = true := by
  decide +kernel
theorem c3463trl_closed : every (GhostNGram.checkLocal c3463M c3463S 3) c3463trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3160365786027823) c3463trll c3463trlr (by decide +kernel) c3463trll_closed c3463trlr_closed
theorem c3463trrl_closed : every (GhostNGram.checkLocal c3463M c3463S 3) c3463trrl.values = true := by
  decide +kernel
theorem c3463trrr_closed : every (GhostNGram.checkLocal c3463M c3463S 3) c3463trrr.values = true := by
  decide +kernel
theorem c3463trr_closed : every (GhostNGram.checkLocal c3463M c3463S 3) c3463trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2663901925755223) c3463trrl c3463trrr (by decide +kernel) c3463trrl_closed c3463trrr_closed
theorem c3463tr_closed : every (GhostNGram.checkLocal c3463M c3463S 3) c3463tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4180145659886391) c3463trl c3463trr (by decide +kernel) c3463trl_closed c3463trr_closed
theorem c3463t_closed : every (GhostNGram.checkLocal c3463M c3463S 3) c3463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2053600586215130) c3463tl c3463tr (by decide +kernel) c3463tl_closed c3463tr_closed
noncomputable def c3463 : VerifiedNonhalting4 := ⟨c3463M,
  GhostNGram.check_neverHalts c3463M c3463S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3463t_closed)⟩
noncomputable def c3464M : Machine 4 := unpackMachine4 8450395237
noncomputable def c3464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf33cfffd0cc8ff3f0f40c10f043f000c00f00c33cfd
noncomputable def c3464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3464t⟩
theorem c3464t_closed : every (GhostNGram.checkLocal c3464M c3464S 1) c3464t.values = true := by
  decide +kernel
noncomputable def c3464 : VerifiedNonhalting4 := ⟨c3464M,
  GhostNGram.check_neverHalts c3464M c3464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3464t_closed)⟩
noncomputable def c3465M : Machine 4 := unpackMachine4 8450395257
noncomputable def c3465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf0cc8cf303040300c33c3d
noncomputable def c3465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3465t⟩
theorem c3465t_closed : every (GhostNGram.checkLocal c3465M c3465S 1) c3465t.values = true := by
  decide +kernel
noncomputable def c3465 : VerifiedNonhalting4 := ⟨c3465M,
  GhostNGram.check_neverHalts c3465M c3465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3465t_closed)⟩
noncomputable def c3466M : Machine 4 := unpackMachine4 8450395297
noncomputable def c3466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf333c0f3fcf433233ccc3df0f430c00c03300304f3d
noncomputable def c3466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3466t⟩
theorem c3466t_closed : every (GhostNGram.checkLocal c3466M c3466S 1) c3466t.values = true := by
  decide +kernel
noncomputable def c3466 : VerifiedNonhalting4 := ⟨c3466M,
  GhostNGram.check_neverHalts c3466M c3466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3466t_closed)⟩
noncomputable def c3467M : Machine 4 := unpackMachine4 8450395337
noncomputable def c3467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c33233cfc3d00c030c0307f3d
noncomputable def c3467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3467t⟩
theorem c3467t_closed : every (GhostNGram.checkLocal c3467M c3467S 1) c3467t.values = true := by
  decide +kernel
noncomputable def c3467 : VerifiedNonhalting4 := ⟨c3467M,
  GhostNGram.check_neverHalts c3467M c3467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3467t_closed)⟩
noncomputable def c3468M : Machine 4 := unpackMachine4 8450395437
noncomputable def c3468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7c3dfcf4cfd3fc033c00c033033c00c1
noncomputable def c3468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf3fccccf0f3ccf33ff7ffd0cc83f3
noncomputable def c3468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3468tl c3468tr
noncomputable def c3468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3468t⟩
theorem c3468tl_closed : every (GhostNGram.checkLocal c3468M c3468S 1) c3468tl.values = true := by
  decide +kernel
theorem c3468tr_closed : every (GhostNGram.checkLocal c3468M c3468S 1) c3468tr.values = true := by
  decide +kernel
theorem c3468t_closed : every (GhostNGram.checkLocal c3468M c3468S 1) c3468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3468tl c3468tr (by decide +kernel) c3468tl_closed c3468tr_closed
noncomputable def c3468 : VerifiedNonhalting4 := ⟨c3468M,
  GhostNGram.check_neverHalts c3468M c3468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3468t_closed)⟩
noncomputable def c3469M : Machine 4 := unpackMachine4 8450395497
noncomputable def c3469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf0cc8cf303040300cf3c3d
noncomputable def c3469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3469t⟩
theorem c3469t_closed : every (GhostNGram.checkLocal c3469M c3469S 1) c3469t.values = true := by
  decide +kernel
noncomputable def c3469 : VerifiedNonhalting4 := ⟨c3469M,
  GhostNGram.check_neverHalts c3469M c3469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3469t_closed)⟩
noncomputable def c3470M : Machine 4 := unpackMachine4 8450395537
noncomputable def c3470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf33cfffd0cc8ff3fcf43c1f0f433c00c00f00307cfd
noncomputable def c3470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3470t⟩
theorem c3470t_closed : every (GhostNGram.checkLocal c3470M c3470S 1) c3470t.values = true := by
  decide +kernel
noncomputable def c3470 : VerifiedNonhalting4 := ⟨c3470M,
  GhostNGram.check_neverHalts c3470M c3470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3470t_closed)⟩
noncomputable def c3471M : Machine 4 := unpackMachine4 8450395557
noncomputable def c3471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c33233cfc3d00c033c0307f3d
noncomputable def c3471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3471t⟩
theorem c3471t_closed : every (GhostNGram.checkLocal c3471M c3471S 1) c3471t.values = true := by
  decide +kernel
noncomputable def c3471 : VerifiedNonhalting4 := ⟨c3471M,
  GhostNGram.check_neverHalts c3471M c3471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3471t_closed)⟩
noncomputable def c3472M : Machine 4 := unpackMachine4 8450395577
noncomputable def c3472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3cccf03c8cf3303fc3dfcf433c00c003c0304332
noncomputable def c3472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3472t⟩
theorem c3472t_closed : every (GhostNGram.checkLocal c3472M c3472S 1) c3472t.values = true := by
  decide +kernel
noncomputable def c3472 : VerifiedNonhalting4 := ⟨c3472M,
  GhostNGram.check_neverHalts c3472M c3472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3472t_closed)⟩
noncomputable def c3473M : Machine 4 := unpackMachine4 8450395597
noncomputable def c3473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf333c0f3fcf433233ccc3df0f433c00c03300304f3d
noncomputable def c3473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3473t⟩
theorem c3473t_closed : every (GhostNGram.checkLocal c3473M c3473S 1) c3473t.values = true := by
  decide +kernel
noncomputable def c3473 : VerifiedNonhalting4 := ⟨c3473M,
  GhostNGram.check_neverHalts c3473M c3473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3473t_closed)⟩
noncomputable def c3474M : Machine 4 := unpackMachine4 11029595217
noncomputable def c3474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c30e33cff3d00c00c1f0f4332
noncomputable def c3474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3474t⟩
theorem c3474t_closed : every (GhostNGram.checkLocal c3474M c3474S 1) c3474t.values = true := by
  decide +kernel
noncomputable def c3474 : VerifiedNonhalting4 := ⟨c3474M,
  GhostNGram.check_neverHalts c3474M c3474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3474t_closed)⟩
noncomputable def c3475M : Machine 4 := unpackMachine4 11061595217
noncomputable def c3475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf33cc3320cf8ff3f3f7c3dfcf40c100c00f00f07ffd
noncomputable def c3475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3475t⟩
theorem c3475t_closed : every (GhostNGram.checkLocal c3475M c3475S 1) c3475t.values = true := by
  decide +kernel
noncomputable def c3475 : VerifiedNonhalting4 := ⟨c3475M,
  GhostNGram.check_neverHalts c3475M c3475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3475t_closed)⟩
noncomputable def c3476M : Machine 4 := unpackMachine4 12309595217
noncomputable def c3476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cccf003803333cfc3dfcf4f0100c0c010304332
noncomputable def c3476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3476t⟩
theorem c3476t_closed : every (GhostNGram.checkLocal c3476M c3476S 1) c3476t.values = true := by
  decide +kernel
noncomputable def c3476 : VerifiedNonhalting4 := ⟨c3476M,
  GhostNGram.check_neverHalts c3476M c3476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3476t_closed)⟩
noncomputable def c3477M : Machine 4 := unpackMachine4 12341595217
noncomputable def c3477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd0f07c3dfcf4f0100c00f030040c1
noncomputable def c3477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333ccf30cc803e00ccff3
noncomputable def c3477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3477tl c3477tr
noncomputable def c3477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3477t⟩
theorem c3477tl_closed : every (GhostNGram.checkLocal c3477M c3477S 1) c3477tl.values = true := by
  decide +kernel
theorem c3477tr_closed : every (GhostNGram.checkLocal c3477M c3477S 1) c3477tr.values = true := by
  decide +kernel
theorem c3477t_closed : every (GhostNGram.checkLocal c3477M c3477S 1) c3477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3477tl c3477tr (by decide +kernel) c3477tl_closed c3477tr_closed
noncomputable def c3477 : VerifiedNonhalting4 := ⟨c3477M,
  GhostNGram.check_neverHalts c3477M c3477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3477t_closed)⟩
noncomputable def c3478M : Machine 4 := unpackMachine4 14850395337
noncomputable def c3478t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff0f433233cfc0c00c000c30300c1
noncomputable def c3478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3478t⟩
theorem c3478t_closed : every (GhostNGram.checkLocal c3478M c3478S 1) c3478t.values = true := by
  decide +kernel
noncomputable def c3478 : VerifiedNonhalting4 := ⟨c3478M,
  GhostNGram.check_neverHalts c3478M c3478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3478t_closed)⟩
noncomputable def c3479M : Machine 4 := unpackMachine4 14850395357
noncomputable def c3479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fccff0cc80f333cc03d30f7c0c00c0c0c0307c3d
noncomputable def c3479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3479t⟩
theorem c3479t_closed : every (GhostNGram.checkLocal c3479M c3479S 1) c3479t.values = true := by
  decide +kernel
noncomputable def c3479 : VerifiedNonhalting4 := ⟨c3479M,
  GhostNGram.check_neverHalts c3479M c3479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3479t_closed)⟩
noncomputable def c3480M : Machine 4 := unpackMachine4 14850395397
noncomputable def c3480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f4cfdff33ccc3f300c1f030ff0ffc0cf000c3c30f3c0ccc
noncomputable def c3480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffcf3f30fc33f33fccf30fcfffd0ff4ffd0cc8ff3
noncomputable def c3480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3480tl c3480tr
noncomputable def c3480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3480t⟩
theorem c3480tl_closed : every (GhostNGram.checkLocal c3480M c3480S 1) c3480tl.values = true := by
  decide +kernel
theorem c3480tr_closed : every (GhostNGram.checkLocal c3480M c3480S 1) c3480tr.values = true := by
  decide +kernel
theorem c3480t_closed : every (GhostNGram.checkLocal c3480M c3480S 1) c3480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3480tl c3480tr (by decide +kernel) c3480tl_closed c3480tr_closed
noncomputable def c3480 : VerifiedNonhalting4 := ⟨c3480M,
  GhostNGram.check_neverHalts c3480M c3480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3480t_closed)⟩
noncomputable def c3481M : Machine 4 := unpackMachine4 14850395437
noncomputable def c3481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0cc8cf3f3fccfd0307c3d33f0030f0c3c3cf3f3cfd
noncomputable def c3481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3481t⟩
theorem c3481t_closed : every (GhostNGram.checkLocal c3481M c3481S 1) c3481t.values = true := by
  decide +kernel
noncomputable def c3481 : VerifiedNonhalting4 := ⟨c3481M,
  GhostNGram.check_neverHalts c3481M c3481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3481t_closed)⟩
noncomputable def c3482M : Machine 4 := unpackMachine4 14850395537
noncomputable def c3482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10ff0ffcfff0cfc00c03f0f0f3cfc
noncomputable def c3482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcff333fc332f0f7cfdfff4cf3
noncomputable def c3482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c3482tl c3482tr
noncomputable def c3482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3482t⟩
theorem c3482tl_closed : every (GhostNGram.checkLocal c3482M c3482S 1) c3482tl.values = true := by
  decide +kernel
theorem c3482tr_closed : every (GhostNGram.checkLocal c3482M c3482S 1) c3482tr.values = true := by
  decide +kernel
theorem c3482t_closed : every (GhostNGram.checkLocal c3482M c3482S 1) c3482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c3482tl c3482tr (by decide +kernel) c3482tl_closed c3482tr_closed
noncomputable def c3482 : VerifiedNonhalting4 := ⟨c3482M,
  GhostNGram.check_neverHalts c3482M c3482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3482t_closed)⟩
noncomputable def c3483M : Machine 4 := unpackMachine4 14850395557
noncomputable def c3483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40c1f0f4cfdf3f0ffc00c3c3c33f3ffc
noncomputable def c3483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3fcccff0ffccf33ff7ffd0cc83f3
noncomputable def c3483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3483tl c3483tr
noncomputable def c3483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3483t⟩
theorem c3483tl_closed : every (GhostNGram.checkLocal c3483M c3483S 1) c3483tl.values = true := by
  decide +kernel
theorem c3483tr_closed : every (GhostNGram.checkLocal c3483M c3483S 1) c3483tr.values = true := by
  decide +kernel
theorem c3483t_closed : every (GhostNGram.checkLocal c3483M c3483S 1) c3483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3483tl c3483tr (by decide +kernel) c3483tl_closed c3483tr_closed
noncomputable def c3483 : VerifiedNonhalting4 := ⟨c3483M,
  GhostNGram.check_neverHalts c3483M c3483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3483t_closed)⟩
noncomputable def c3484M : Machine 4 := unpackMachine4 14850395597
noncomputable def c3484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0cc8cf30304030f0f3c3d
noncomputable def c3484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3484t⟩
theorem c3484t_closed : every (GhostNGram.checkLocal c3484M c3484S 1) c3484t.values = true := by
  decide +kernel
noncomputable def c3484 : VerifiedNonhalting4 := ⟨c3484M,
  GhostNGram.check_neverHalts c3484M c3484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3484t_closed)⟩
noncomputable def c3485M : Machine 4 := unpackMachine4 16130395217
noncomputable def c3485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x33cccfff0f40300304332
noncomputable def c3485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3485t⟩
theorem c3485t_closed : every (GhostNGram.checkLocal c3485M c3485S 1) c3485t.values = true := by
  decide +kernel
noncomputable def c3485 : VerifiedNonhalting4 := ⟨c3485M,
  GhostNGram.check_neverHalts c3485M c3485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3485t_closed)⟩
noncomputable def c3486M : Machine 4 := unpackMachine4 21250395237
noncomputable def c3486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff0f433233cc3cc00c000c03300c1
noncomputable def c3486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3486t⟩
theorem c3486t_closed : every (GhostNGram.checkLocal c3486M c3486S 1) c3486t.values = true := by
  decide +kernel
noncomputable def c3486 : VerifiedNonhalting4 := ⟨c3486M,
  GhostNGram.check_neverHalts c3486M c3486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3486t_closed)⟩
noncomputable def c3487M : Machine 4 := unpackMachine4 21250395257
noncomputable def c3487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf0f40fd33f40c100c03f00f303c1
noncomputable def c3487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3fcccff0ffccf33ff7ffd0cc83f3
noncomputable def c3487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3487tl c3487tr
noncomputable def c3487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3487t⟩
theorem c3487tl_closed : every (GhostNGram.checkLocal c3487M c3487S 1) c3487tl.values = true := by
  decide +kernel
theorem c3487tr_closed : every (GhostNGram.checkLocal c3487M c3487S 1) c3487tr.values = true := by
  decide +kernel
theorem c3487t_closed : every (GhostNGram.checkLocal c3487M c3487S 1) c3487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3487tl c3487tr (by decide +kernel) c3487tl_closed c3487tr_closed
noncomputable def c3487 : VerifiedNonhalting4 := ⟨c3487M,
  GhostNGram.check_neverHalts c3487M c3487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3487t_closed)⟩
noncomputable def c3488M : Machine 4 := unpackMachine4 21250395297
noncomputable def c3488t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff3fcc33233cc0fff3f43c1f0f43cc00c03f00307ffd
noncomputable def c3488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3488t⟩
theorem c3488t_closed : every (GhostNGram.checkLocal c3488M c3488S 1) c3488t.values = true := by
  decide +kernel
noncomputable def c3488 : VerifiedNonhalting4 := ⟨c3488M,
  GhostNGram.check_neverHalts c3488M c3488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3488t_closed)⟩
noncomputable def c3489M : Machine 4 := unpackMachine4 21250395337
noncomputable def c3489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffccf3fff43323fcfc3dfcf43cc00c03300307cfd
noncomputable def c3489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3489t⟩
theorem c3489t_closed : every (GhostNGram.checkLocal c3489M c3489S 1) c3489t.values = true := by
  decide +kernel
noncomputable def c3489 : VerifiedNonhalting4 := ⟨c3489M,
  GhostNGram.check_neverHalts c3489M c3489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3489t_closed)⟩
noncomputable def c3490M : Machine 4 := unpackMachine4 21250395377
noncomputable def c3490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc33233ccff3f0f7cfd00c03cc0307ffd
noncomputable def c3490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3490t⟩
theorem c3490t_closed : every (GhostNGram.checkLocal c3490M c3490S 1) c3490t.values = true := by
  decide +kernel
noncomputable def c3490 : VerifiedNonhalting4 := ⟨c3490M,
  GhostNGram.check_neverHalts c3490M c3490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3490t_closed)⟩
noncomputable def c3491M : Machine 4 := unpackMachine4 21250395437
noncomputable def c3491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f043fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c3491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0cc8cf333f7cfdfff4ff3
noncomputable def c3491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3491tl c3491tr
noncomputable def c3491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3491t⟩
theorem c3491tl_closed : every (GhostNGram.checkLocal c3491M c3491S 1) c3491tl.values = true := by
  decide +kernel
theorem c3491tr_closed : every (GhostNGram.checkLocal c3491M c3491S 1) c3491tr.values = true := by
  decide +kernel
theorem c3491t_closed : every (GhostNGram.checkLocal c3491M c3491S 1) c3491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3491tl c3491tr (by decide +kernel) c3491tl_closed c3491tr_closed
noncomputable def c3491 : VerifiedNonhalting4 := ⟨c3491M,
  GhostNGram.check_neverHalts c3491M c3491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3491t_closed)⟩
noncomputable def c3492M : Machine 4 := unpackMachine4 21250395457
noncomputable def c3492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffccf3fff43323fcfcfdf0f4cfd03040300fc03fc0f04ffd
noncomputable def c3492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3492t⟩
theorem c3492t_closed : every (GhostNGram.checkLocal c3492M c3492S 1) c3492t.values = true := by
  decide +kernel
noncomputable def c3492 : VerifiedNonhalting4 := ⟨c3492M,
  GhostNGram.check_neverHalts c3492M c3492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3492t_closed)⟩
noncomputable def c3493M : Machine 4 := unpackMachine4 21250395497
noncomputable def c3493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0cc8cf303040300ff3c3d
noncomputable def c3493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3493t⟩
theorem c3493t_closed : every (GhostNGram.checkLocal c3493M c3493S 1) c3493t.values = true := by
  decide +kernel
noncomputable def c3493 : VerifiedNonhalting4 := ⟨c3493M,
  GhostNGram.check_neverHalts c3493M c3493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3493t_closed)⟩
noncomputable def c3494M : Machine 4 := unpackMachine4 21250395537
noncomputable def c3494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffccf3fff43323fcc3c1f0f43fc00c03f00307cfd
noncomputable def c3494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3494t⟩
theorem c3494t_closed : every (GhostNGram.checkLocal c3494M c3494S 1) c3494t.values = true := by
  decide +kernel
noncomputable def c3494 : VerifiedNonhalting4 := ⟨c3494M,
  GhostNGram.check_neverHalts c3494M c3494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3494t_closed)⟩
noncomputable def c3495M : Machine 4 := unpackMachine4 21250395557
noncomputable def c3495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0cc8cf33fcfc3df3f40c100c03fc0f07ffd
noncomputable def c3495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3495t⟩
theorem c3495t_closed : every (GhostNGram.checkLocal c3495M c3495S 1) c3495t.values = true := by
  decide +kernel
noncomputable def c3495 : VerifiedNonhalting4 := ⟨c3495M,
  GhostNGram.check_neverHalts c3495M c3495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3495t_closed)⟩
noncomputable def c3496M : Machine 4 := unpackMachine4 21250395577
noncomputable def c3496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0fc8cf33fcfcfdfff40c100c03fcf0f4332
noncomputable def c3496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3496t⟩
theorem c3496t_closed : every (GhostNGram.checkLocal c3496M c3496S 1) c3496t.values = true := by
  decide +kernel
noncomputable def c3496 : VerifiedNonhalting4 := ⟨c3496M,
  GhostNGram.check_neverHalts c3496M c3496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3496t_closed)⟩
noncomputable def c3497M : Machine 4 := unpackMachine4 21250395597
noncomputable def c3497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f40c100c03f00ff03c1
noncomputable def c3497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3f3fff433233ccff3
noncomputable def c3497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3497tl c3497tr
noncomputable def c3497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3497t⟩
theorem c3497tl_closed : every (GhostNGram.checkLocal c3497M c3497S 1) c3497tl.values = true := by
  decide +kernel
theorem c3497tr_closed : every (GhostNGram.checkLocal c3497M c3497S 1) c3497tr.values = true := by
  decide +kernel
theorem c3497t_closed : every (GhostNGram.checkLocal c3497M c3497S 1) c3497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3497tl c3497tr (by decide +kernel) c3497tl_closed c3497tr_closed
noncomputable def c3497 : VerifiedNonhalting4 := ⟨c3497M,
  GhostNGram.check_neverHalts c3497M c3497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3497t_closed)⟩
noncomputable def c3498M : Machine 4 := unpackMachine4 22530395217
noncomputable def c3498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc3f30cc8cf33fccffdf3f43fdf0f403003043c133f7ffd
noncomputable def c3498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3498t⟩
theorem c3498t_closed : every (GhostNGram.checkLocal c3498M c3498S 1) c3498t.values = true := by
  decide +kernel
noncomputable def c3498 : VerifiedNonhalting4 := ⟨c3498M,
  GhostNGram.check_neverHalts c3498M c3498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3498t_closed)⟩
noncomputable def c3499M : Machine 4 := unpackMachine4 23829595217
noncomputable def c3499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffccf30cc83ce3fcff3df3f40c100c0330f0f7ffd
noncomputable def c3499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3499t⟩
theorem c3499t_closed : every (GhostNGram.checkLocal c3499M c3499S 1) c3499t.values = true := by
  decide +kernel
noncomputable def c3499 : VerifiedNonhalting4 := ⟨c3499M,
  GhostNGram.check_neverHalts c3499M c3499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3499t_closed)⟩
noncomputable def c3500M : Machine 4 := unpackMachine4 23861595217
noncomputable def c3500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffccf30cc83fe3fcfc3df3f40c100c03f00f07ffd
noncomputable def c3500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3500t⟩
theorem c3500t_closed : every (GhostNGram.checkLocal c3500M c3500S 1) c3500t.values = true := by
  decide +kernel
noncomputable def c3500 : VerifiedNonhalting4 := ⟨c3500M,
  GhostNGram.check_neverHalts c3500M c3500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3500t_closed)⟩
noncomputable def c3501M : Machine 4 := unpackMachine4 25090395217
noncomputable def c3501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff3fcccf30fcccfffff7cfd3ff7c3d00c00c133f4332
noncomputable def c3501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3501t⟩
theorem c3501t_closed : every (GhostNGram.checkLocal c3501M c3501S 1) c3501t.values = true := by
  decide +kernel
noncomputable def c3501 : VerifiedNonhalting4 := ⟨c3501M,
  GhostNGram.check_neverHalts c3501M c3501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3501t_closed)⟩
noncomputable def c3502M : Machine 4 := unpackMachine4 837443237
noncomputable def c3502tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0333f000330f000c303003c03f0
noncomputable def c3502tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04cc1f3040c1c3303cccf330c1
noncomputable def c3502tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c3502tll c3502tlr
noncomputable def c3502trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3bf32f03b3323f07fc10cc8f32
noncomputable def c3502trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcffce3c3bf0ef338cf3
noncomputable def c3502tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c3502trl c3502trr
noncomputable def c3502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c3502tl c3502tr
noncomputable def c3502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3502t⟩
theorem c3502tll_closed : every (GhostNGram.checkLocal c3502M c3502S 1) c3502tll.values = true := by
  decide +kernel
theorem c3502tlr_closed : every (GhostNGram.checkLocal c3502M c3502S 1) c3502tlr.values = true := by
  decide +kernel
theorem c3502tl_closed : every (GhostNGram.checkLocal c3502M c3502S 1) c3502tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c3502tll c3502tlr (by decide +kernel) c3502tll_closed c3502tlr_closed
theorem c3502trl_closed : every (GhostNGram.checkLocal c3502M c3502S 1) c3502trl.values = true := by
  decide +kernel
theorem c3502trr_closed : every (GhostNGram.checkLocal c3502M c3502S 1) c3502trr.values = true := by
  decide +kernel
theorem c3502tr_closed : every (GhostNGram.checkLocal c3502M c3502S 1) c3502tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c3502trl c3502trr (by decide +kernel) c3502trl_closed c3502trr_closed
theorem c3502t_closed : every (GhostNGram.checkLocal c3502M c3502S 1) c3502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c3502tl c3502tr (by decide +kernel) c3502tl_closed c3502tr_closed
noncomputable def c3502 : VerifiedNonhalting4 := ⟨c3502M,
  GhostNGram.check_neverHalts c3502M c3502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3502t_closed)⟩
noncomputable def c3503M : Machine 4 := unpackMachine4 837451257
noncomputable def c3503tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cc0f3000cc0300ccc3c03f000c303003c33f0
noncomputable def c3503tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x373c13f07fc13307cc100040c1c3043c1
noncomputable def c3503tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c3503tll c3503tlr
noncomputable def c3503trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc38f32fccbc0ef0c83320f34032c0cb332
noncomputable def c3503trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff3ff38c333c3bf0ef33bc33
noncomputable def c3503tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c3503trl c3503trr
noncomputable def c3503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3503tl c3503tr
noncomputable def c3503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3503t⟩
theorem c3503tll_closed : every (GhostNGram.checkLocal c3503M c3503S 1) c3503tll.values = true := by
  decide +kernel
theorem c3503tlr_closed : every (GhostNGram.checkLocal c3503M c3503S 1) c3503tlr.values = true := by
  decide +kernel
theorem c3503tl_closed : every (GhostNGram.checkLocal c3503M c3503S 1) c3503tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c3503tll c3503tlr (by decide +kernel) c3503tll_closed c3503tlr_closed
theorem c3503trl_closed : every (GhostNGram.checkLocal c3503M c3503S 1) c3503trl.values = true := by
  decide +kernel
theorem c3503trr_closed : every (GhostNGram.checkLocal c3503M c3503S 1) c3503trr.values = true := by
  decide +kernel
theorem c3503tr_closed : every (GhostNGram.checkLocal c3503M c3503S 1) c3503tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c3503trl c3503trr (by decide +kernel) c3503trl_closed c3503trr_closed
theorem c3503t_closed : every (GhostNGram.checkLocal c3503M c3503S 1) c3503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3503tl c3503tr (by decide +kernel) c3503tl_closed c3503tr_closed
noncomputable def c3503 : VerifiedNonhalting4 := ⟨c3503M,
  GhostNGram.check_neverHalts c3503M c3503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3503t_closed)⟩
noncomputable def c3504M : Machine 4 := unpackMachine4 837459257
noncomputable def c3504tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x700cc3333ccc3c03f000c303003c33f0
noncomputable def c3504tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd3f07fc100343c1c304cc1f3073c1
noncomputable def c3504tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3504tll c3504tlr
noncomputable def c3504trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3bf32f03830e0ccb33200cb032f0c8f32
noncomputable def c3504trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fccc33fc3bcceff3bc33
noncomputable def c3504tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3504trl c3504trr
noncomputable def c3504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3504tl c3504tr
noncomputable def c3504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3504t⟩
theorem c3504tll_closed : every (GhostNGram.checkLocal c3504M c3504S 1) c3504tll.values = true := by
  decide +kernel
theorem c3504tlr_closed : every (GhostNGram.checkLocal c3504M c3504S 1) c3504tlr.values = true := by
  decide +kernel
theorem c3504tl_closed : every (GhostNGram.checkLocal c3504M c3504S 1) c3504tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3504tll c3504tlr (by decide +kernel) c3504tll_closed c3504tlr_closed
theorem c3504trl_closed : every (GhostNGram.checkLocal c3504M c3504S 1) c3504trl.values = true := by
  decide +kernel
theorem c3504trr_closed : every (GhostNGram.checkLocal c3504M c3504S 1) c3504trr.values = true := by
  decide +kernel
theorem c3504tr_closed : every (GhostNGram.checkLocal c3504M c3504S 1) c3504tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3504trl c3504trr (by decide +kernel) c3504trl_closed c3504trr_closed
theorem c3504t_closed : every (GhostNGram.checkLocal c3504M c3504S 1) c3504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3504tl c3504tr (by decide +kernel) c3504tl_closed c3504tr_closed
noncomputable def c3504 : VerifiedNonhalting4 := ⟨c3504M,
  GhostNGram.check_neverHalts c3504M c3504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3504t_closed)⟩
noncomputable def c3505M : Machine 4 := unpackMachine4 837467257
noncomputable def c3505tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cc0f3000cc0300ccc3c03f000c303003c33f0
noncomputable def c3505tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xd03373c13f07fc13307cc100040c1c3043c1
noncomputable def c3505tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c3505tll c3505tlr
noncomputable def c3505trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ecc3bf32003bc0e0ccb33200cb032f0c8f32
noncomputable def c3505trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfc3333cfcf30f3bfcefc380cef338c33
noncomputable def c3505tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3505trl c3505trr
noncomputable def c3505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3505tl c3505tr
noncomputable def c3505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3505t⟩
theorem c3505tll_closed : every (GhostNGram.checkLocal c3505M c3505S 1) c3505tll.values = true := by
  decide +kernel
theorem c3505tlr_closed : every (GhostNGram.checkLocal c3505M c3505S 1) c3505tlr.values = true := by
  decide +kernel
theorem c3505tl_closed : every (GhostNGram.checkLocal c3505M c3505S 1) c3505tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c3505tll c3505tlr (by decide +kernel) c3505tll_closed c3505tlr_closed
theorem c3505trl_closed : every (GhostNGram.checkLocal c3505M c3505S 1) c3505trl.values = true := by
  decide +kernel
theorem c3505trr_closed : every (GhostNGram.checkLocal c3505M c3505S 1) c3505trr.values = true := by
  decide +kernel
theorem c3505tr_closed : every (GhostNGram.checkLocal c3505M c3505S 1) c3505tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3505trl c3505trr (by decide +kernel) c3505trl_closed c3505trr_closed
theorem c3505t_closed : every (GhostNGram.checkLocal c3505M c3505S 1) c3505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3505tl c3505tr (by decide +kernel) c3505tl_closed c3505tr_closed
noncomputable def c3505 : VerifiedNonhalting4 := ⟨c3505M,
  GhostNGram.check_neverHalts c3505M c3505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3505t_closed)⟩
noncomputable def c3506M : Machine 4 := unpackMachine4 837475257
noncomputable def c3506tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38071b6149d20000e0a6e5000060d01e6000ece40000e31b5101f0000e36000a00718d800000000600f3700001803cdc000d5100000003201
noncomputable def c3506tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38003993000e38c676ce938000483624e000120dca60000483000038da878079807174600000190e08000463638201e60001c380038076c4e
noncomputable def c3506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1427137102722) c3506tl c3506tr
noncomputable def c3506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 10 3 5 0x799e6e729937294c4a4e9624e749c0038000), c3506t⟩
theorem c3506tl_closed : every (GhostNGram.checkLocal c3506M c3506S 2) c3506tl.values = true := by
  decide +kernel
theorem c3506tr_closed : every (GhostNGram.checkLocal c3506M c3506S 2) c3506tr.values = true := by
  decide +kernel
theorem c3506t_closed : every (GhostNGram.checkLocal c3506M c3506S 2) c3506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1427137102722) c3506tl c3506tr (by decide +kernel) c3506tl_closed c3506tr_closed
noncomputable def c3506 : VerifiedNonhalting4 := ⟨c3506M,
  GhostNGram.check_neverHalts c3506M c3506S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3506t_closed)⟩
noncomputable def c3507M : Machine 4 := unpackMachine4 837491257
noncomputable def c3507tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7c00038d83cd8000d110f36014f4443cd8a53d110f36014a7a000000000600f3600001803cd80029e80f36294a7a0
noncomputable def c3507tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e6a53ecc40798003b3101e6053ecc4000000320101f0a53e36000a00718d80028a7c63626c4000050d
noncomputable def c3507tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33287370968) c3507tll c3507tlr
noncomputable def c3507trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x79800060e000ea7c6d840000064382000118d8e080003e31b519b1005294f66c4294a53d000038c6d440038071b61
noncomputable def c3507trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xef8c676c0038003993000e38c676c0038076c4e0000f8da878079807164601e6a7c5918003a9f6c4e
noncomputable def c3507tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14903838) c3507trl c3507trr
noncomputable def c3507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2663953507645) c3507tl c3507tr
noncomputable def c3507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xf8c4718a9f100e2a53c0a7a94a029400280018000), (unpackWindows 4 3 5 0x1e679b00038000), c3507t⟩
theorem c3507tll_closed : every (GhostNGram.checkLocal c3507M c3507S 2) c3507tll.values = true := by
  decide +kernel
theorem c3507tlr_closed : every (GhostNGram.checkLocal c3507M c3507S 2) c3507tlr.values = true := by
  decide +kernel
theorem c3507tl_closed : every (GhostNGram.checkLocal c3507M c3507S 2) c3507tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33287370968) c3507tll c3507tlr (by decide +kernel) c3507tll_closed c3507tlr_closed
theorem c3507trl_closed : every (GhostNGram.checkLocal c3507M c3507S 2) c3507trl.values = true := by
  decide +kernel
theorem c3507trr_closed : every (GhostNGram.checkLocal c3507M c3507S 2) c3507trr.values = true := by
  decide +kernel
theorem c3507tr_closed : every (GhostNGram.checkLocal c3507M c3507S 2) c3507tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14903838) c3507trl c3507trr (by decide +kernel) c3507trl_closed c3507trr_closed
theorem c3507t_closed : every (GhostNGram.checkLocal c3507M c3507S 2) c3507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2663953507645) c3507tl c3507tr (by decide +kernel) c3507tl_closed c3507tr_closed
noncomputable def c3507 : VerifiedNonhalting4 := ⟨c3507M,
  GhostNGram.check_neverHalts c3507M c3507S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3507t_closed)⟩
noncomputable def c3508M : Machine 4 := unpackMachine4 837499257
noncomputable def c3508tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x12748000382add20000e080000e73d613d5c00320a407a8003d39000e01cf5e400c00739e80000000c804f57000354c00000000600f57000018001fc000e7a2ae5000060d
noncomputable def c3508tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf5e800cac3000e39cebafb5b80004833a4e000120ee938000483000e000ea4c07a8190eba01ea01cdd380000e7ac1e000139e8e0807a800070eaf6a0002ec8003807af56
noncomputable def c3508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c3508tl c3508tr
noncomputable def c3508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe7300e600300018000), (unpackWindows 11 3 5 0x7af7b5bd7b501ea7abab74a4e9ba4e749c0038000), c3508t⟩
theorem c3508tl_closed : every (GhostNGram.checkLocal c3508M c3508S 2) c3508tl.values = true := by
  decide +kernel
theorem c3508tr_closed : every (GhostNGram.checkLocal c3508M c3508S 2) c3508tr.values = true := by
  decide +kernel
theorem c3508t_closed : every (GhostNGram.checkLocal c3508M c3508S 2) c3508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c3508tl c3508tr (by decide +kernel) c3508tl_closed c3508tr_closed
noncomputable def c3508 : VerifiedNonhalting4 := ⟨c3508M,
  GhostNGram.check_neverHalts c3508M c3508S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3508t_closed)⟩
noncomputable def c3509M : Machine 4 := unpackMachine4 837507257
noncomputable def c3509tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x700cc3333ccc3c03f000c303003c33f0
noncomputable def c3509tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd3f07fc100343c1c304cc1f3073c1
noncomputable def c3509tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3509tll c3509tlr
noncomputable def c3509trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3bf32f03830e0ccb33200cb032f0c8f32
noncomputable def c3509trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fccc33fc3bcceff3bc33
noncomputable def c3509tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3509trl c3509trr
noncomputable def c3509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3509tl c3509tr
noncomputable def c3509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3509t⟩
theorem c3509tll_closed : every (GhostNGram.checkLocal c3509M c3509S 1) c3509tll.values = true := by
  decide +kernel
theorem c3509tlr_closed : every (GhostNGram.checkLocal c3509M c3509S 1) c3509tlr.values = true := by
  decide +kernel
theorem c3509tl_closed : every (GhostNGram.checkLocal c3509M c3509S 1) c3509tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3509tll c3509tlr (by decide +kernel) c3509tll_closed c3509tlr_closed
theorem c3509trl_closed : every (GhostNGram.checkLocal c3509M c3509S 1) c3509trl.values = true := by
  decide +kernel
theorem c3509trr_closed : every (GhostNGram.checkLocal c3509M c3509S 1) c3509trr.values = true := by
  decide +kernel
theorem c3509tr_closed : every (GhostNGram.checkLocal c3509M c3509S 1) c3509tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3509trl c3509trr (by decide +kernel) c3509trl_closed c3509trr_closed
theorem c3509t_closed : every (GhostNGram.checkLocal c3509M c3509S 1) c3509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3509tl c3509tr (by decide +kernel) c3509tl_closed c3509tr_closed
noncomputable def c3509 : VerifiedNonhalting4 := ⟨c3509M,
  GhostNGram.check_neverHalts c3509M c3509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3509t_closed)⟩
noncomputable def c3510M : Machine 4 := unpackMachine4 837515257
noncomputable def c3510tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x49d20000e0a374800038201ea000f4e40000e73d61000e01cf5c400c00739e80000000c804f57000354c00000000600f57000018001f8000e7a2ae5000060d
noncomputable def c3510tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3d5c00322ac0038e73aebba4e000120dd1b8000483000e000ea4c07a807374e000e01eb9580000e7ac1e000139e8e0807a800070eaba20002ec8e938000483
noncomputable def c3510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c3510tl c3510tr
noncomputable def c3510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ce601cc0018000), (unpackWindows 10 3 5 0x1d1b80f5aba27aba374a4e9ba4e749c0038000), c3510t⟩
theorem c3510tl_closed : every (GhostNGram.checkLocal c3510M c3510S 2) c3510tl.values = true := by
  decide +kernel
theorem c3510tr_closed : every (GhostNGram.checkLocal c3510M c3510S 2) c3510tr.values = true := by
  decide +kernel
theorem c3510t_closed : every (GhostNGram.checkLocal c3510M c3510S 2) c3510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c3510tl c3510tr (by decide +kernel) c3510tl_closed c3510tr_closed
noncomputable def c3510 : VerifiedNonhalting4 := ⟨c3510M,
  GhostNGram.check_neverHalts c3510M c3510S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3510t_closed)⟩
noncomputable def c3511M : Machine 4 := unpackMachine4 837531257
noncomputable def c3511tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33333ccc030c0cc3330f00fc0c3000c303003c33f0
noncomputable def c3511tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf703dcf04fc1ff04cc1f3040c10007001c3043c1
noncomputable def c3511tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c3511tll c3511tlr
noncomputable def c3511trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccbc0e0ccb3323ccb03230cb3fdc3f43fd00cbc32
noncomputable def c3511trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfc3333cfcf3f33bfcecc38f0efc38c33
noncomputable def c3511tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c3511trl c3511trr
noncomputable def c3511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3511tl c3511tr
noncomputable def c3511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3511t⟩
theorem c3511tll_closed : every (GhostNGram.checkLocal c3511M c3511S 1) c3511tll.values = true := by
  decide +kernel
theorem c3511tlr_closed : every (GhostNGram.checkLocal c3511M c3511S 1) c3511tlr.values = true := by
  decide +kernel
theorem c3511tl_closed : every (GhostNGram.checkLocal c3511M c3511S 1) c3511tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c3511tll c3511tlr (by decide +kernel) c3511tll_closed c3511tlr_closed
theorem c3511trl_closed : every (GhostNGram.checkLocal c3511M c3511S 1) c3511trl.values = true := by
  decide +kernel
theorem c3511trr_closed : every (GhostNGram.checkLocal c3511M c3511S 1) c3511trr.values = true := by
  decide +kernel
theorem c3511tr_closed : every (GhostNGram.checkLocal c3511M c3511S 1) c3511tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c3511trl c3511trr (by decide +kernel) c3511trl_closed c3511trr_closed
theorem c3511t_closed : every (GhostNGram.checkLocal c3511M c3511S 1) c3511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3511tl c3511tr (by decide +kernel) c3511tl_closed c3511tr_closed
noncomputable def c3511 : VerifiedNonhalting4 := ⟨c3511M,
  GhostNGram.check_neverHalts c3511M c3511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3511t_closed)⟩
noncomputable def c3512M : Machine 4 := unpackMachine4 837539257
noncomputable def c3512tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c010304001c3333cc30043f0cfc00f000c3030c3c300c
noncomputable def c3512tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd30f7c3d03f4fc1ff043c13307cc1cf0403d
noncomputable def c3512tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c3512tll c3512tlr
noncomputable def c3512trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc038c0e3ccbf32003bc320cc80323ff7ffdc0cb332
noncomputable def c3512trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff3f0cccf3f3cfcceff38f0e0c3b30efc38c33
noncomputable def c3512tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c3512trl c3512trr
noncomputable def c3512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3512tl c3512tr
noncomputable def c3512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3512t⟩
theorem c3512tll_closed : every (GhostNGram.checkLocal c3512M c3512S 1) c3512tll.values = true := by
  decide +kernel
theorem c3512tlr_closed : every (GhostNGram.checkLocal c3512M c3512S 1) c3512tlr.values = true := by
  decide +kernel
theorem c3512tl_closed : every (GhostNGram.checkLocal c3512M c3512S 1) c3512tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c3512tll c3512tlr (by decide +kernel) c3512tll_closed c3512tlr_closed
theorem c3512trl_closed : every (GhostNGram.checkLocal c3512M c3512S 1) c3512trl.values = true := by
  decide +kernel
theorem c3512trr_closed : every (GhostNGram.checkLocal c3512M c3512S 1) c3512trr.values = true := by
  decide +kernel
theorem c3512tr_closed : every (GhostNGram.checkLocal c3512M c3512S 1) c3512tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c3512trl c3512trr (by decide +kernel) c3512trl_closed c3512trr_closed
theorem c3512t_closed : every (GhostNGram.checkLocal c3512M c3512S 1) c3512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3512tl c3512tr (by decide +kernel) c3512tl_closed c3512tr_closed
noncomputable def c3512 : VerifiedNonhalting4 := ⟨c3512M,
  GhostNGram.check_neverHalts c3512M c3512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3512t_closed)⟩
noncomputable def c3513M : Machine 4 := unpackMachine4 837547257
noncomputable def c3513tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x1030700cc3333ccc3c03f000c303003c33f0
noncomputable def c3513tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc803d03f43fdcf04fc13307cc10f07fc1
noncomputable def c3513tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c3513tll c3513tlr
noncomputable def c3513trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330e3c38c0ef03830eccc8f3230cbc320ccbf32
noncomputable def c3513trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff3ff38c33333bcce3f3bc33
noncomputable def c3513tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c3513trl c3513trr
noncomputable def c3513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3513tl c3513tr
noncomputable def c3513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3513t⟩
theorem c3513tll_closed : every (GhostNGram.checkLocal c3513M c3513S 1) c3513tll.values = true := by
  decide +kernel
theorem c3513tlr_closed : every (GhostNGram.checkLocal c3513M c3513S 1) c3513tlr.values = true := by
  decide +kernel
theorem c3513tl_closed : every (GhostNGram.checkLocal c3513M c3513S 1) c3513tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c3513tll c3513tlr (by decide +kernel) c3513tll_closed c3513tlr_closed
theorem c3513trl_closed : every (GhostNGram.checkLocal c3513M c3513S 1) c3513trl.values = true := by
  decide +kernel
theorem c3513trr_closed : every (GhostNGram.checkLocal c3513M c3513S 1) c3513trr.values = true := by
  decide +kernel
theorem c3513tr_closed : every (GhostNGram.checkLocal c3513M c3513S 1) c3513tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c3513trl c3513trr (by decide +kernel) c3513trl_closed c3513trr_closed
theorem c3513t_closed : every (GhostNGram.checkLocal c3513M c3513S 1) c3513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3513tl c3513tr (by decide +kernel) c3513tl_closed c3513tr_closed
noncomputable def c3513 : VerifiedNonhalting4 := ⟨c3513M,
  GhostNGram.check_neverHalts c3513M c3513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3513t_closed)⟩
noncomputable def c3514M : Machine 4 := unpackMachine4 837555257
noncomputable def c3514tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38071b6149d20000e0a6e5000068d01e6000ece40000e31b5101f0000e36000a00718d800000000600f3700001803cdc000d5100000003201
noncomputable def c3514tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38003993000e38c676ce9380004836a4e000120dca68000483000038da878079807174600000190e08000463638201e60001c380038076c4e
noncomputable def c3514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1431432070018) c3514tl c3514tr
noncomputable def c3514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 10 3 5 0x799e6e729b37294d4a4e96a4e749c0038000), c3514t⟩
theorem c3514tl_closed : every (GhostNGram.checkLocal c3514M c3514S 2) c3514tl.values = true := by
  decide +kernel
theorem c3514tr_closed : every (GhostNGram.checkLocal c3514M c3514S 2) c3514tr.values = true := by
  decide +kernel
theorem c3514t_closed : every (GhostNGram.checkLocal c3514M c3514S 2) c3514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1431432070018) c3514tl c3514tr (by decide +kernel) c3514tl_closed c3514tr_closed
noncomputable def c3514 : VerifiedNonhalting4 := ⟨c3514M,
  GhostNGram.check_neverHalts c3514M c3514S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3514t_closed)⟩
noncomputable def c3515M : Machine 4 := unpackMachine4 837571257
noncomputable def c3515tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x700cc3333ccc3c03f000c303003c33f0
noncomputable def c3515tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd3f07fc100f43c1c304cc1f3073c1
noncomputable def c3515tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3515tll c3515tlr
noncomputable def c3515trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3bf32f03830e0ccb33200cb032f0c8f32
noncomputable def c3515trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fccc33fc3bcceff3bc33
noncomputable def c3515tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3515trl c3515trr
noncomputable def c3515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3515tl c3515tr
noncomputable def c3515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3515t⟩
theorem c3515tll_closed : every (GhostNGram.checkLocal c3515M c3515S 1) c3515tll.values = true := by
  decide +kernel
theorem c3515tlr_closed : every (GhostNGram.checkLocal c3515M c3515S 1) c3515tlr.values = true := by
  decide +kernel
theorem c3515tl_closed : every (GhostNGram.checkLocal c3515M c3515S 1) c3515tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3515tll c3515tlr (by decide +kernel) c3515tll_closed c3515tlr_closed
theorem c3515trl_closed : every (GhostNGram.checkLocal c3515M c3515S 1) c3515trl.values = true := by
  decide +kernel
theorem c3515trr_closed : every (GhostNGram.checkLocal c3515M c3515S 1) c3515trr.values = true := by
  decide +kernel
theorem c3515tr_closed : every (GhostNGram.checkLocal c3515M c3515S 1) c3515tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3515trl c3515trr (by decide +kernel) c3515trl_closed c3515trr_closed
theorem c3515t_closed : every (GhostNGram.checkLocal c3515M c3515S 1) c3515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3515tl c3515tr (by decide +kernel) c3515tl_closed c3515tr_closed
noncomputable def c3515 : VerifiedNonhalting4 := ⟨c3515M,
  GhostNGram.check_neverHalts c3515M c3515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3515t_closed)⟩
noncomputable def c3516M : Machine 4 := unpackMachine4 837579257
noncomputable def c3516tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x700cc3333ccc3c03f000c303003c33f0
noncomputable def c3516tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd3f07fc100f43c1c304cc1f3073c1
noncomputable def c3516tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3516tll c3516tlr
noncomputable def c3516trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3bf32f03830e0ccb33200cb032f0c8f32
noncomputable def c3516trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fccc33fc3bcceff3bc33
noncomputable def c3516tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3516trl c3516trr
noncomputable def c3516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3516tl c3516tr
noncomputable def c3516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3516t⟩
theorem c3516tll_closed : every (GhostNGram.checkLocal c3516M c3516S 1) c3516tll.values = true := by
  decide +kernel
theorem c3516tlr_closed : every (GhostNGram.checkLocal c3516M c3516S 1) c3516tlr.values = true := by
  decide +kernel
theorem c3516tl_closed : every (GhostNGram.checkLocal c3516M c3516S 1) c3516tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3516tll c3516tlr (by decide +kernel) c3516tll_closed c3516tlr_closed
theorem c3516trl_closed : every (GhostNGram.checkLocal c3516M c3516S 1) c3516trl.values = true := by
  decide +kernel
theorem c3516trr_closed : every (GhostNGram.checkLocal c3516M c3516S 1) c3516trr.values = true := by
  decide +kernel
theorem c3516tr_closed : every (GhostNGram.checkLocal c3516M c3516S 1) c3516tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3516trl c3516trr (by decide +kernel) c3516trl_closed c3516trr_closed
theorem c3516t_closed : every (GhostNGram.checkLocal c3516M c3516S 1) c3516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3516tl c3516tr (by decide +kernel) c3516tl_closed c3516tr_closed
noncomputable def c3516 : VerifiedNonhalting4 := ⟨c3516M,
  GhostNGram.check_neverHalts c3516M c3516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3516t_closed)⟩
noncomputable def c3517M : Machine 4 := unpackMachine4 837595257
noncomputable def c3517tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3070c1c3333cc00043f0cfc00f000c3030c3c300c
noncomputable def c3517tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3032f0c80fd0ff40323f07fc1f3043c1cf0403d
noncomputable def c3517tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c3517tll c3517tlr
noncomputable def c3517trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccef33b30e3c3bf0e303bc0eccc8f32fcc830e
noncomputable def c3517trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfcf30fcf3f303cf0f3ff38c33f0cccf3
noncomputable def c3517tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c3517trl c3517trr
noncomputable def c3517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3517tl c3517tr
noncomputable def c3517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3517t⟩
theorem c3517tll_closed : every (GhostNGram.checkLocal c3517M c3517S 1) c3517tll.values = true := by
  decide +kernel
theorem c3517tlr_closed : every (GhostNGram.checkLocal c3517M c3517S 1) c3517tlr.values = true := by
  decide +kernel
theorem c3517tl_closed : every (GhostNGram.checkLocal c3517M c3517S 1) c3517tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c3517tll c3517tlr (by decide +kernel) c3517tll_closed c3517tlr_closed
theorem c3517trl_closed : every (GhostNGram.checkLocal c3517M c3517S 1) c3517trl.values = true := by
  decide +kernel
theorem c3517trr_closed : every (GhostNGram.checkLocal c3517M c3517S 1) c3517trr.values = true := by
  decide +kernel
theorem c3517tr_closed : every (GhostNGram.checkLocal c3517M c3517S 1) c3517tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c3517trl c3517trr (by decide +kernel) c3517trl_closed c3517trr_closed
theorem c3517t_closed : every (GhostNGram.checkLocal c3517M c3517S 1) c3517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3517tl c3517tr (by decide +kernel) c3517tl_closed c3517tr_closed
noncomputable def c3517 : VerifiedNonhalting4 := ⟨c3517M,
  GhostNGram.check_neverHalts c3517M c3517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3517t_closed)⟩
noncomputable def c3518M : Machine 4 := unpackMachine4 837443277
noncomputable def c3518tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33000cc0300ccc3c03f000c303003c33f0
noncomputable def c3518tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb3c13f07fc13307cc1cf300c1c3043c1
noncomputable def c3518tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c3518tll c3518tlr
noncomputable def c3518trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3830ecc38f0efcc800e0ccb3323ccbc0e
noncomputable def c3518trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fccc33f3383ceff3bc33
noncomputable def c3518tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c3518trl c3518trr
noncomputable def c3518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3518tl c3518tr
noncomputable def c3518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3518t⟩
theorem c3518tll_closed : every (GhostNGram.checkLocal c3518M c3518S 1) c3518tll.values = true := by
  decide +kernel
theorem c3518tlr_closed : every (GhostNGram.checkLocal c3518M c3518S 1) c3518tlr.values = true := by
  decide +kernel
theorem c3518tl_closed : every (GhostNGram.checkLocal c3518M c3518S 1) c3518tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c3518tll c3518tlr (by decide +kernel) c3518tll_closed c3518tlr_closed
theorem c3518trl_closed : every (GhostNGram.checkLocal c3518M c3518S 1) c3518trl.values = true := by
  decide +kernel
theorem c3518trr_closed : every (GhostNGram.checkLocal c3518M c3518S 1) c3518trr.values = true := by
  decide +kernel
theorem c3518tr_closed : every (GhostNGram.checkLocal c3518M c3518S 1) c3518tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c3518trl c3518trr (by decide +kernel) c3518trl_closed c3518trr_closed
theorem c3518t_closed : every (GhostNGram.checkLocal c3518M c3518S 1) c3518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3518tl c3518tr (by decide +kernel) c3518tl_closed c3518tr_closed
noncomputable def c3518 : VerifiedNonhalting4 := ⟨c3518M,
  GhostNGram.check_neverHalts c3518M c3518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3518t_closed)⟩
noncomputable def c3519M : Machine 4 := unpackMachine4 3397443297
noncomputable def c3519tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2674800038256e60000e080038071b6101e6000ecc40000e31b5149d20000e0800a00718d8629c0000804f36000354400000000600f36000018001f0000e3600000003201
noncomputable def c3519tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe000e64c0038e319dbdcce000120e6c5000070f62b6000264c0798071646000e01db1380000e36a1e000118d8e08079800060e9b1400136e8e938000483
noncomputable def c3519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c3519tl c3519tr
noncomputable def c3519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 11 3 5 0xc56d5b980f33cd9362a674a4e9dcce749c0038000), c3519t⟩
theorem c3519tl_closed : every (GhostNGram.checkLocal c3519M c3519S 2) c3519tl.values = true := by
  decide +kernel
theorem c3519tr_closed : every (GhostNGram.checkLocal c3519M c3519S 2) c3519tr.values = true := by
  decide +kernel
theorem c3519t_closed : every (GhostNGram.checkLocal c3519M c3519S 2) c3519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c3519tl c3519tr (by decide +kernel) c3519tl_closed c3519tr_closed
noncomputable def c3519 : VerifiedNonhalting4 := ⟨c3519M,
  GhostNGram.check_neverHalts c3519M c3519S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3519t_closed)⟩
noncomputable def c3520M : Machine 4 := unpackMachine4 8517443297
noncomputable def c3520tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf33f0cc33330c3033c0c3c333f0c3c03f0ccc0030c0c033003c300c
noncomputable def c3520tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc8cf2f3c8f320ccb332fcc8c323f07fc10f070c13307cc1cf07c32
noncomputable def c3520tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3520tll c3520tlr
noncomputable def c3520trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccc333cccf033ff38033f0cfccefc38ccecc38c0ef03830e3c38fce
noncomputable def c3520trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33c3cffc3fc0f0c3c0cfffcf3f33fcfcf3c3cccf30fcc00f
noncomputable def c3520tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c3520trl c3520trr
noncomputable def c3520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3520tl c3520tr
noncomputable def c3520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c3520t⟩
theorem c3520tll_closed : every (GhostNGram.checkLocal c3520M c3520S 1) c3520tll.values = true := by
  decide +kernel
theorem c3520tlr_closed : every (GhostNGram.checkLocal c3520M c3520S 1) c3520tlr.values = true := by
  decide +kernel
theorem c3520tl_closed : every (GhostNGram.checkLocal c3520M c3520S 1) c3520tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3520tll c3520tlr (by decide +kernel) c3520tll_closed c3520tlr_closed
theorem c3520trl_closed : every (GhostNGram.checkLocal c3520M c3520S 1) c3520trl.values = true := by
  decide +kernel
theorem c3520trr_closed : every (GhostNGram.checkLocal c3520M c3520S 1) c3520trr.values = true := by
  decide +kernel
theorem c3520tr_closed : every (GhostNGram.checkLocal c3520M c3520S 1) c3520tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c3520trl c3520trr (by decide +kernel) c3520trl_closed c3520trr_closed
theorem c3520t_closed : every (GhostNGram.checkLocal c3520M c3520S 1) c3520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3520tl c3520tr (by decide +kernel) c3520tl_closed c3520tr_closed
noncomputable def c3520 : VerifiedNonhalting4 := ⟨c3520M,
  GhostNGram.check_neverHalts c3520M c3520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3520t_closed)⟩
noncomputable def c3521M : Machine 4 := unpackMachine4 9797443297
noncomputable def c3521tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2bf4800038200000190e080038073c7101ea000f0c40000e73c5949d20000e0800b00739e00000000c804f56000354c00000000600f56000018001f8000e780f56000e829
noncomputable def c3521tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf5d800eac3000e39ceb8eac5000070ffa4e000120f75f8000483000e000ea4c07a807364e000e01e395807a81d0db201ea00018380000e78b1eaeea0003ee8e938000483
noncomputable def c3521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82281346) c3521tl c3521tr
noncomputable def c3521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe7300e600380018000), (unpackWindows 11 3 5 0x1bafcf5dd77501ea7ab2bf4a4e9fa4e749c0038000), c3521t⟩
theorem c3521tl_closed : every (GhostNGram.checkLocal c3521M c3521S 2) c3521tl.values = true := by
  decide +kernel
theorem c3521tr_closed : every (GhostNGram.checkLocal c3521M c3521S 2) c3521tr.values = true := by
  decide +kernel
theorem c3521t_closed : every (GhostNGram.checkLocal c3521M c3521S 2) c3521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82281346) c3521tl c3521tr (by decide +kernel) c3521tl_closed c3521tr_closed
noncomputable def c3521 : VerifiedNonhalting4 := ⟨c3521M,
  GhostNGram.check_neverHalts c3521M c3521S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3521t_closed)⟩
noncomputable def c3522M : Machine 4 := unpackMachine4 16197443297
noncomputable def c3522tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9aa801c636007d00038d853f4000e36000a00718d852380002240f35000344400000000600f3500001807cd400006033350003444
noncomputable def c3522tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x190e080038071b699a9e01c6da66a40011b71000038c6d44f350e31b510000000c8040798003b2953e6000eca73350e31b51
noncomputable def c3522tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1410494104065) c3522tll c3522tlr
noncomputable def c3522trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x53e6000151a6a40004e363cd438da8fb3350e36a3eccd408d9e88079c636caa01e600014380000e36a1e3cd408d9e8a799c636caa
noncomputable def c3522trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x333c8e319db9a9e004676c0038e319db3cf238c676e6a4000068f9e6601c55180038076d4e9a9e01db5380038003993
noncomputable def c3522tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32615372102) c3522trl c3522trr
noncomputable def c3522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73622402) c3522tl c3522tr
noncomputable def c3522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe3100e200440018000), (unpackWindows 11 3 5 0x199e4f3ccf3353e603ce6a7e66a3cd535200038000), c3522t⟩
theorem c3522tll_closed : every (GhostNGram.checkLocal c3522M c3522S 2) c3522tll.values = true := by
  decide +kernel
theorem c3522tlr_closed : every (GhostNGram.checkLocal c3522M c3522S 2) c3522tlr.values = true := by
  decide +kernel
theorem c3522tl_closed : every (GhostNGram.checkLocal c3522M c3522S 2) c3522tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1410494104065) c3522tll c3522tlr (by decide +kernel) c3522tll_closed c3522tlr_closed
theorem c3522trl_closed : every (GhostNGram.checkLocal c3522M c3522S 2) c3522trl.values = true := by
  decide +kernel
theorem c3522trr_closed : every (GhostNGram.checkLocal c3522M c3522S 2) c3522trr.values = true := by
  decide +kernel
theorem c3522tr_closed : every (GhostNGram.checkLocal c3522M c3522S 2) c3522tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32615372102) c3522trl c3522trr (by decide +kernel) c3522trl_closed c3522trr_closed
theorem c3522t_closed : every (GhostNGram.checkLocal c3522M c3522S 2) c3522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73622402) c3522tl c3522tr (by decide +kernel) c3522tl_closed c3522tr_closed
noncomputable def c3522 : VerifiedNonhalting4 := ⟨c3522M,
  GhostNGram.check_neverHalts c3522M c3522S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3522t_closed)⟩
noncomputable def c3523M : Machine 4 := unpackMachine4 21317443297
noncomputable def c3523tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cccfc300cc3330f000c303003c03f0
noncomputable def c3523tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323f07fc130c83c1c304cc1f3073c1
noncomputable def c3523tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3523tll c3523tlr
noncomputable def c3523trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccecc38f0efc3bc0eccc8f32fcc830e
noncomputable def c3523trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffcc03f03ffcf300cfc3333ccff3
noncomputable def c3523tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c3523trl c3523trr
noncomputable def c3523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3523tl c3523tr
noncomputable def c3523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3523t⟩
theorem c3523tll_closed : every (GhostNGram.checkLocal c3523M c3523S 1) c3523tll.values = true := by
  decide +kernel
theorem c3523tlr_closed : every (GhostNGram.checkLocal c3523M c3523S 1) c3523tlr.values = true := by
  decide +kernel
theorem c3523tl_closed : every (GhostNGram.checkLocal c3523M c3523S 1) c3523tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3523tll c3523tlr (by decide +kernel) c3523tll_closed c3523tlr_closed
theorem c3523trl_closed : every (GhostNGram.checkLocal c3523M c3523S 1) c3523trl.values = true := by
  decide +kernel
theorem c3523trr_closed : every (GhostNGram.checkLocal c3523M c3523S 1) c3523trr.values = true := by
  decide +kernel
theorem c3523tr_closed : every (GhostNGram.checkLocal c3523M c3523S 1) c3523tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c3523trl c3523trr (by decide +kernel) c3523trl_closed c3523trr_closed
theorem c3523t_closed : every (GhostNGram.checkLocal c3523M c3523S 1) c3523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3523tl c3523tr (by decide +kernel) c3523tl_closed c3523tr_closed
noncomputable def c3523 : VerifiedNonhalting4 := ⟨c3523M,
  GhostNGram.check_neverHalts c3523M c3523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3523t_closed)⟩
noncomputable def c3524M : Machine 4 := unpackMachine4 22597443297
noncomputable def c3524tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cccfc300cc3330f000c303003c03f0
noncomputable def c3524tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323f07fc130c83c1c304cc1f3073c1
noncomputable def c3524tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3524tll c3524tlr
noncomputable def c3524trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccecc38f0efc3bc0eccc8f32fcc830e
noncomputable def c3524trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffcc03f03ffcf300cfc3333ccff3
noncomputable def c3524tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c3524trl c3524trr
noncomputable def c3524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3524tl c3524tr
noncomputable def c3524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3524t⟩
theorem c3524tll_closed : every (GhostNGram.checkLocal c3524M c3524S 1) c3524tll.values = true := by
  decide +kernel
theorem c3524tlr_closed : every (GhostNGram.checkLocal c3524M c3524S 1) c3524tlr.values = true := by
  decide +kernel
theorem c3524tl_closed : every (GhostNGram.checkLocal c3524M c3524S 1) c3524tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3524tll c3524tlr (by decide +kernel) c3524tll_closed c3524tlr_closed
theorem c3524trl_closed : every (GhostNGram.checkLocal c3524M c3524S 1) c3524trl.values = true := by
  decide +kernel
theorem c3524trr_closed : every (GhostNGram.checkLocal c3524M c3524S 1) c3524trr.values = true := by
  decide +kernel
theorem c3524tr_closed : every (GhostNGram.checkLocal c3524M c3524S 1) c3524tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c3524trl c3524trr (by decide +kernel) c3524trl_closed c3524trr_closed
theorem c3524t_closed : every (GhostNGram.checkLocal c3524M c3524S 1) c3524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3524tl c3524tr (by decide +kernel) c3524tl_closed c3524tr_closed
noncomputable def c3524 : VerifiedNonhalting4 := ⟨c3524M,
  GhostNGram.check_neverHalts c3524M c3524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3524t_closed)⟩
noncomputable def c3525M : Machine 4 := unpackMachine4 837451337
noncomputable def c3525tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0f30fcc3c3000c303030c3330
noncomputable def c3525tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3330cc33300c0fc33f0003030c
noncomputable def c3525tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12528) c3525tll c3525tlr
noncomputable def c3525trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340cd3334fc13307cc10f07fc1
noncomputable def c3525trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcffce33cff0ef03830e3c3bcce
noncomputable def c3525tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3525trl c3525trr
noncomputable def c3525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3525tl c3525tr
noncomputable def c3525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3525t⟩
theorem c3525tll_closed : every (GhostNGram.checkLocal c3525M c3525S 1) c3525tll.values = true := by
  decide +kernel
theorem c3525tlr_closed : every (GhostNGram.checkLocal c3525M c3525S 1) c3525tlr.values = true := by
  decide +kernel
theorem c3525tl_closed : every (GhostNGram.checkLocal c3525M c3525S 1) c3525tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12528) c3525tll c3525tlr (by decide +kernel) c3525tll_closed c3525tlr_closed
theorem c3525trl_closed : every (GhostNGram.checkLocal c3525M c3525S 1) c3525trl.values = true := by
  decide +kernel
theorem c3525trr_closed : every (GhostNGram.checkLocal c3525M c3525S 1) c3525trr.values = true := by
  decide +kernel
theorem c3525tr_closed : every (GhostNGram.checkLocal c3525M c3525S 1) c3525tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3525trl c3525trr (by decide +kernel) c3525trl_closed c3525trr_closed
theorem c3525t_closed : every (GhostNGram.checkLocal c3525M c3525S 1) c3525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3525tl c3525tr (by decide +kernel) c3525tl_closed c3525tr_closed
noncomputable def c3525 : VerifiedNonhalting4 := ⟨c3525M,
  GhostNGram.check_neverHalts c3525M c3525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3525t_closed)⟩
noncomputable def c3526M : Machine 4 := unpackMachine4 837459337
noncomputable def c3526tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc303f0ffcc0c0f0f03c0f330fccc0f030000c3c030fc0c0ff30
noncomputable def c3526tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3000100307c0ccf0f33cfcc33fc3cff0f0fc00ff0c3fc3c00c
noncomputable def c3526tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50160) c3526tlll c3526tllr
noncomputable def c3526tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3f043fc103f070fc133f0733c13cf0703c13c307f0c10cf07f3c1
noncomputable def c3526tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330cd3c334cf0df3c3430cdf0034c30d3ff07ffc130037c30d
noncomputable def c3526tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212929) c3526tlrl c3526tlrr
noncomputable def c3526tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c3526tll c3526tlr
noncomputable def c3526trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0cc80f32fc0c8033230cc8c032f00c8fccd0f3373ccdff334f032
noncomputable def c3526trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f30e03c38330eccc38f30e3fccbff32f3cc83f32cfcc8f00e
noncomputable def c3526trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c3526trll c3526trlr
noncomputable def c3526trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcefff3bf0ce3cf3bf3ce3fc3bff0ef3c383f0ecfc38f0ce
noncomputable def c3526trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff3fffcff3f30ffcf3ff30cfcf33f3fc0cc30f3cc3ccf3f3
noncomputable def c3526trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c3526trrl c3526trrr
noncomputable def c3526tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53006) c3526trl c3526trr
noncomputable def c3526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c3526tl c3526tr
noncomputable def c3526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 7 3 2 0x3f3f30fc300), c3526t⟩
theorem c3526tlll_closed : every (GhostNGram.checkLocal c3526M c3526S 2) c3526tlll.values = true := by
  decide +kernel
theorem c3526tllr_closed : every (GhostNGram.checkLocal c3526M c3526S 2) c3526tllr.values = true := by
  decide +kernel
theorem c3526tll_closed : every (GhostNGram.checkLocal c3526M c3526S 2) c3526tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50160) c3526tlll c3526tllr (by decide +kernel) c3526tlll_closed c3526tllr_closed
theorem c3526tlrl_closed : every (GhostNGram.checkLocal c3526M c3526S 2) c3526tlrl.values = true := by
  decide +kernel
theorem c3526tlrr_closed : every (GhostNGram.checkLocal c3526M c3526S 2) c3526tlrr.values = true := by
  decide +kernel
theorem c3526tlr_closed : every (GhostNGram.checkLocal c3526M c3526S 2) c3526tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212929) c3526tlrl c3526tlrr (by decide +kernel) c3526tlrl_closed c3526tlrr_closed
theorem c3526tl_closed : every (GhostNGram.checkLocal c3526M c3526S 2) c3526tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c3526tll c3526tlr (by decide +kernel) c3526tll_closed c3526tlr_closed
theorem c3526trll_closed : every (GhostNGram.checkLocal c3526M c3526S 2) c3526trll.values = true := by
  decide +kernel
theorem c3526trlr_closed : every (GhostNGram.checkLocal c3526M c3526S 2) c3526trlr.values = true := by
  decide +kernel
theorem c3526trl_closed : every (GhostNGram.checkLocal c3526M c3526S 2) c3526trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c3526trll c3526trlr (by decide +kernel) c3526trll_closed c3526trlr_closed
theorem c3526trrl_closed : every (GhostNGram.checkLocal c3526M c3526S 2) c3526trrl.values = true := by
  decide +kernel
theorem c3526trrr_closed : every (GhostNGram.checkLocal c3526M c3526S 2) c3526trrr.values = true := by
  decide +kernel
theorem c3526trr_closed : every (GhostNGram.checkLocal c3526M c3526S 2) c3526trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c3526trrl c3526trrr (by decide +kernel) c3526trrl_closed c3526trrr_closed
theorem c3526tr_closed : every (GhostNGram.checkLocal c3526M c3526S 2) c3526tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53006) c3526trl c3526trr (by decide +kernel) c3526trl_closed c3526trr_closed
theorem c3526t_closed : every (GhostNGram.checkLocal c3526M c3526S 2) c3526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c3526tl c3526tr (by decide +kernel) c3526tl_closed c3526tr_closed
noncomputable def c3526 : VerifiedNonhalting4 := ⟨c3526M,
  GhostNGram.check_neverHalts c3526M c3526S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3526t_closed)⟩
noncomputable def c3527M : Machine 4 := unpackMachine4 837467337
noncomputable def c3527tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f00fc0f30fcc00f0f0c033000c303030c3330
noncomputable def c3527tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf04cc1f3043c1cf300c1c03330cc3330c1
noncomputable def c3527tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13296) c3527tll c3527tlr
noncomputable def c3527trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xec03b3323ccbf323337ccdff040cdc334332
noncomputable def c3527trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff3fc3bcce0c3b30e3c3bfce
noncomputable def c3527tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c3527trl c3527trr
noncomputable def c3527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c3527tl c3527tr
noncomputable def c3527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c3527t⟩
theorem c3527tll_closed : every (GhostNGram.checkLocal c3527M c3527S 1) c3527tll.values = true := by
  decide +kernel
theorem c3527tlr_closed : every (GhostNGram.checkLocal c3527M c3527S 1) c3527tlr.values = true := by
  decide +kernel
theorem c3527tl_closed : every (GhostNGram.checkLocal c3527M c3527S 1) c3527tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13296) c3527tll c3527tlr (by decide +kernel) c3527tll_closed c3527tlr_closed
theorem c3527trl_closed : every (GhostNGram.checkLocal c3527M c3527S 1) c3527trl.values = true := by
  decide +kernel
theorem c3527trr_closed : every (GhostNGram.checkLocal c3527M c3527S 1) c3527trr.values = true := by
  decide +kernel
theorem c3527tr_closed : every (GhostNGram.checkLocal c3527M c3527S 1) c3527tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c3527trl c3527trr (by decide +kernel) c3527trl_closed c3527trr_closed
theorem c3527t_closed : every (GhostNGram.checkLocal c3527M c3527S 1) c3527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c3527tl c3527tr (by decide +kernel) c3527tl_closed c3527tr_closed
noncomputable def c3527 : VerifiedNonhalting4 := ⟨c3527M,
  GhostNGram.check_neverHalts c3527M c3527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3527t_closed)⟩
noncomputable def c3528M : Machine 4 := unpackMachine4 837491337
noncomputable def c3528tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c0f30fcc00f0f0c033000c303030c3330
noncomputable def c3528tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c0c3330c3c30c0ccfc000cc033c0c
noncomputable def c3528tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1008) c3528tll c3528tlr
noncomputable def c3528trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3f07fc10337cc1cf300c133043c1
noncomputable def c3528trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3f33bfce33ccf0e0ccbc0e0c3bf0e
noncomputable def c3528tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3528trl c3528trr
noncomputable def c3528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c3528tl c3528tr
noncomputable def c3528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3528t⟩
theorem c3528tll_closed : every (GhostNGram.checkLocal c3528M c3528S 1) c3528tll.values = true := by
  decide +kernel
theorem c3528tlr_closed : every (GhostNGram.checkLocal c3528M c3528S 1) c3528tlr.values = true := by
  decide +kernel
theorem c3528tl_closed : every (GhostNGram.checkLocal c3528M c3528S 1) c3528tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1008) c3528tll c3528tlr (by decide +kernel) c3528tll_closed c3528tlr_closed
theorem c3528trl_closed : every (GhostNGram.checkLocal c3528M c3528S 1) c3528trl.values = true := by
  decide +kernel
theorem c3528trr_closed : every (GhostNGram.checkLocal c3528M c3528S 1) c3528trr.values = true := by
  decide +kernel
theorem c3528tr_closed : every (GhostNGram.checkLocal c3528M c3528S 1) c3528tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3528trl c3528trr (by decide +kernel) c3528trl_closed c3528trr_closed
theorem c3528t_closed : every (GhostNGram.checkLocal c3528M c3528S 1) c3528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c3528tl c3528tr (by decide +kernel) c3528tl_closed c3528tr_closed
noncomputable def c3528 : VerifiedNonhalting4 := ⟨c3528M,
  GhostNGram.check_neverHalts c3528M c3528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3528t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part138
