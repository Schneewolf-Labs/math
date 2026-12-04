import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c3452M : Machine 4 := unpackMachine4 2595989357
noncomputable def c3452t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c0cc20c0f803fe003c4033d000c0f0300c33030fd
noncomputable def c3452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c3452t⟩
theorem c3452t_closed : every (GhostNGram.checkLocal c3452M c3452S 2) c3452t.values = true := by
  decide +kernel
noncomputable def c3452 : VerifiedNonhalting4 := ⟨c3452M,
  GhostNGram.check_neverHalts c3452M c3452S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3452t_closed)⟩
noncomputable def c3453M : Machine 4 := unpackMachine4 100789357
noncomputable def c3453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fccf330fccfc33c0c3c30cccffc3cf00fc3f3000c3c3003c0c0c
noncomputable def c3453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3030ff8ffe03f8c3e3cf8cfe3ff4f3d33f4c3d0fc403d0cf40c2
noncomputable def c3453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3453tl c3453tr
noncomputable def c3453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3453t⟩
theorem c3453tl_closed : every (GhostNGram.checkLocal c3453M c3453S 1) c3453tl.values = true := by
  decide +kernel
theorem c3453tr_closed : every (GhostNGram.checkLocal c3453M c3453S 1) c3453tr.values = true := by
  decide +kernel
theorem c3453t_closed : every (GhostNGram.checkLocal c3453M c3453S 1) c3453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3453tl c3453tr (by decide +kernel) c3453tl_closed c3453tr_closed
noncomputable def c3453 : VerifiedNonhalting4 := ⟨c3453M,
  GhostNGram.check_neverHalts c3453M c3453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3453t_closed)⟩
noncomputable def c3454M : Machine 4 := unpackMachine4 164789357
noncomputable def c3454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff300f1f333f0c3330fccf033ff03033f3000c3c30f3c0f0c
noncomputable def c3454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff830333f8f3e03f83fe0308cfd3ff433d00f4c3d3cf4c3e
noncomputable def c3454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3454tl c3454tr
noncomputable def c3454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3454t⟩
theorem c3454tl_closed : every (GhostNGram.checkLocal c3454M c3454S 1) c3454tl.values = true := by
  decide +kernel
theorem c3454tr_closed : every (GhostNGram.checkLocal c3454M c3454S 1) c3454tr.values = true := by
  decide +kernel
theorem c3454t_closed : every (GhostNGram.checkLocal c3454M c3454S 1) c3454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3454tl c3454tr (by decide +kernel) c3454tl_closed c3454tr_closed
noncomputable def c3454 : VerifiedNonhalting4 := ⟨c3454M,
  GhostNGram.check_neverHalts c3454M c3454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3454t_closed)⟩
noncomputable def c3455M : Machine 4 := unpackMachine4 228789357
noncomputable def c3455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ccc3f33cf000c3c30fcc3ff0
noncomputable def c3455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cf3e0ff83c233f4ffd0308c3e
noncomputable def c3455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c3455tl c3455tr
noncomputable def c3455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3455t⟩
theorem c3455tl_closed : every (GhostNGram.checkLocal c3455M c3455S 1) c3455tl.values = true := by
  decide +kernel
theorem c3455tr_closed : every (GhostNGram.checkLocal c3455M c3455S 1) c3455tr.values = true := by
  decide +kernel
theorem c3455t_closed : every (GhostNGram.checkLocal c3455M c3455S 1) c3455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c3455tl c3455tr (by decide +kernel) c3455tl_closed c3455tr_closed
noncomputable def c3455 : VerifiedNonhalting4 := ⟨c3455M,
  GhostNGram.check_neverHalts c3455M c3455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3455t_closed)⟩
noncomputable def c3456M : Machine 4 := unpackMachine4 420789357
noncomputable def c3456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cf3e0ff80c233f4ffd30f80f13330fccf3c0030f0c3f30ffc033d
noncomputable def c3456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3456t⟩
theorem c3456t_closed : every (GhostNGram.checkLocal c3456M c3456S 1) c3456t.values = true := by
  decide +kernel
noncomputable def c3456 : VerifiedNonhalting4 := ⟨c3456M,
  GhostNGram.check_neverHalts c3456M c3456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3456t_closed)⟩
noncomputable def c3457M : Machine 4 := unpackMachine4 548789357
noncomputable def c3457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d3330fcc03c7cf000c3c30fcc3ff0
noncomputable def c3457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c3fe000cc3e3ff40020308f3e
noncomputable def c3457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3457tl c3457tr
noncomputable def c3457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3457t⟩
theorem c3457tl_closed : every (GhostNGram.checkLocal c3457M c3457S 1) c3457tl.values = true := by
  decide +kernel
theorem c3457tr_closed : every (GhostNGram.checkLocal c3457M c3457S 1) c3457tr.values = true := by
  decide +kernel
theorem c3457t_closed : every (GhostNGram.checkLocal c3457M c3457S 1) c3457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3457tl c3457tr (by decide +kernel) c3457tl_closed c3457tr_closed
noncomputable def c3457 : VerifiedNonhalting4 := ⟨c3457M,
  GhostNGram.check_neverHalts c3457M c3457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3457t_closed)⟩
noncomputable def c3458M : Machine 4 := unpackMachine4 612789357
noncomputable def c3458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ccc3f33cf000c3c30fcc3ff0
noncomputable def c3458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c3fe000cc3e33f4ffd0308f3e
noncomputable def c3458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c3458tl c3458tr
noncomputable def c3458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3458t⟩
theorem c3458tl_closed : every (GhostNGram.checkLocal c3458M c3458S 1) c3458tl.values = true := by
  decide +kernel
theorem c3458tr_closed : every (GhostNGram.checkLocal c3458M c3458S 1) c3458tr.values = true := by
  decide +kernel
theorem c3458t_closed : every (GhostNGram.checkLocal c3458M c3458S 1) c3458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c3458tl c3458tr (by decide +kernel) c3458tl_closed c3458tr_closed
noncomputable def c3458 : VerifiedNonhalting4 := ⟨c3458M,
  GhostNGram.check_neverHalts c3458M c3458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3458t_closed)⟩
noncomputable def c3459M : Machine 4 := unpackMachine4 740789357
noncomputable def c3459tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7ff03330fcc33c3cf000c3c30fcc0ff0
noncomputable def c3459tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33330f8f3e0ff80c233f43fd3ff43c2
noncomputable def c3459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c3459tl c3459tr
noncomputable def c3459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3459t⟩
theorem c3459tl_closed : every (GhostNGram.checkLocal c3459M c3459S 1) c3459tl.values = true := by
  decide +kernel
theorem c3459tr_closed : every (GhostNGram.checkLocal c3459M c3459S 1) c3459tr.values = true := by
  decide +kernel
theorem c3459t_closed : every (GhostNGram.checkLocal c3459M c3459S 1) c3459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c3459tl c3459tr (by decide +kernel) c3459tl_closed c3459tr_closed
noncomputable def c3459 : VerifiedNonhalting4 := ⟨c3459M,
  GhostNGram.check_neverHalts c3459M c3459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3459t_closed)⟩
noncomputable def c3460M : Machine 4 := unpackMachine4 804789357
noncomputable def c3460tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c3033c0c3c33cf000c3c30fcc3ff0
noncomputable def c3460tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d3fc403d30f40f1f330fccff30cf1
noncomputable def c3460tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c3460tll c3460tlr
noncomputable def c3460trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3efff40c230fbcfd3cf7f3d33f4ffd
noncomputable def c3460trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccffefffbcfefcf80fe33f83fe
noncomputable def c3460tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c3460trl c3460trr
noncomputable def c3460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c3460tl c3460tr
noncomputable def c3460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3460t⟩
theorem c3460tll_closed : every (GhostNGram.checkLocal c3460M c3460S 1) c3460tll.values = true := by
  decide +kernel
theorem c3460tlr_closed : every (GhostNGram.checkLocal c3460M c3460S 1) c3460tlr.values = true := by
  decide +kernel
theorem c3460tl_closed : every (GhostNGram.checkLocal c3460M c3460S 1) c3460tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c3460tll c3460tlr (by decide +kernel) c3460tll_closed c3460tlr_closed
theorem c3460trl_closed : every (GhostNGram.checkLocal c3460M c3460S 1) c3460trl.values = true := by
  decide +kernel
theorem c3460trr_closed : every (GhostNGram.checkLocal c3460M c3460S 1) c3460trr.values = true := by
  decide +kernel
theorem c3460tr_closed : every (GhostNGram.checkLocal c3460M c3460S 1) c3460tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c3460trl c3460trr (by decide +kernel) c3460trl_closed c3460trr_closed
theorem c3460t_closed : every (GhostNGram.checkLocal c3460M c3460S 1) c3460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c3460tl c3460tr (by decide +kernel) c3460tl_closed c3460tr_closed
noncomputable def c3460 : VerifiedNonhalting4 := ⟨c3460M,
  GhostNGram.check_neverHalts c3460M c3460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3460t_closed)⟩
noncomputable def c3461M : Machine 4 := unpackMachine4 1060789357
noncomputable def c3461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf13f33fcc3330f0cfc33ccc3033cf0ffc3f3000c3c3003c3c0c
noncomputable def c3461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff833333f8f3e03f83fe0308cfd3ff433d00f4c3d3cf4c3e
noncomputable def c3461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3461tl c3461tr
noncomputable def c3461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3461t⟩
theorem c3461tl_closed : every (GhostNGram.checkLocal c3461M c3461S 1) c3461tl.values = true := by
  decide +kernel
theorem c3461tr_closed : every (GhostNGram.checkLocal c3461M c3461S 1) c3461tr.values = true := by
  decide +kernel
theorem c3461t_closed : every (GhostNGram.checkLocal c3461M c3461S 1) c3461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3461tl c3461tr (by decide +kernel) c3461tl_closed c3461tr_closed
noncomputable def c3461 : VerifiedNonhalting4 := ⟨c3461M,
  GhostNGram.check_neverHalts c3461M c3461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3461t_closed)⟩
noncomputable def c3462M : Machine 4 := unpackMachine4 1124789357
noncomputable def c3462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccf3e0ff80c233f4ffd30f80f13330fccf3c0030f0c3f30ffc033d
noncomputable def c3462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3462t⟩
theorem c3462t_closed : every (GhostNGram.checkLocal c3462M c3462S 1) c3462t.values = true := by
  decide +kernel
noncomputable def c3462 : VerifiedNonhalting4 := ⟨c3462M,
  GhostNGram.check_neverHalts c3462M c3462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3462t_closed)⟩
noncomputable def c3463M : Machine 4 := unpackMachine4 1188789357
noncomputable def c3463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccf3e0ff80c233f4ffd30f80f13330fccf3c0030f0c3f30ffc033d
noncomputable def c3463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3463t⟩
theorem c3463t_closed : every (GhostNGram.checkLocal c3463M c3463S 1) c3463t.values = true := by
  decide +kernel
noncomputable def c3463 : VerifiedNonhalting4 := ⟨c3463M,
  GhostNGram.check_neverHalts c3463M c3463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3463t_closed)⟩
noncomputable def c3464M : Machine 4 := unpackMachine4 1252789357
noncomputable def c3464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d3330fcc03c7cf000c3c30fcc3ff0
noncomputable def c3464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303ccf3e3ff40c230f83fe
noncomputable def c3464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3464tl c3464tr
noncomputable def c3464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3464t⟩
theorem c3464tl_closed : every (GhostNGram.checkLocal c3464M c3464S 1) c3464tl.values = true := by
  decide +kernel
theorem c3464tr_closed : every (GhostNGram.checkLocal c3464M c3464S 1) c3464tr.values = true := by
  decide +kernel
theorem c3464t_closed : every (GhostNGram.checkLocal c3464M c3464S 1) c3464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3464tl c3464tr (by decide +kernel) c3464tl_closed c3464tr_closed
noncomputable def c3464 : VerifiedNonhalting4 := ⟨c3464M,
  GhostNGram.check_neverHalts c3464M c3464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3464t_closed)⟩
noncomputable def c3465M : Machine 4 := unpackMachine4 1317589357
noncomputable def c3465tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0cf033cf0cfc3ff0ccc3f3000c3030f0c30f0
noncomputable def c3465tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc4cf1f3c4ff13f33fccfc30cccf3300f1
noncomputable def c3465tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c3465tll c3465tlr
noncomputable def c3465trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf230fbcfd3ff7ffd3cf7f3d30f7c3d0cf4cfd
noncomputable def c3465trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3cffefff8c0f33fbcfe3cfbf3e03f83fe
noncomputable def c3465tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3465trl c3465trr
noncomputable def c3465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c3465tl c3465tr
noncomputable def c3465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3465t⟩
theorem c3465tll_closed : every (GhostNGram.checkLocal c3465M c3465S 1) c3465tll.values = true := by
  decide +kernel
theorem c3465tlr_closed : every (GhostNGram.checkLocal c3465M c3465S 1) c3465tlr.values = true := by
  decide +kernel
theorem c3465tl_closed : every (GhostNGram.checkLocal c3465M c3465S 1) c3465tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c3465tll c3465tlr (by decide +kernel) c3465tll_closed c3465tlr_closed
theorem c3465trl_closed : every (GhostNGram.checkLocal c3465M c3465S 1) c3465trl.values = true := by
  decide +kernel
theorem c3465trr_closed : every (GhostNGram.checkLocal c3465M c3465S 1) c3465trr.values = true := by
  decide +kernel
theorem c3465tr_closed : every (GhostNGram.checkLocal c3465M c3465S 1) c3465tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3465trl c3465trr (by decide +kernel) c3465trl_closed c3465trr_closed
theorem c3465t_closed : every (GhostNGram.checkLocal c3465M c3465S 1) c3465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c3465tl c3465tr (by decide +kernel) c3465tl_closed c3465tr_closed
noncomputable def c3465 : VerifiedNonhalting4 := ⟨c3465M,
  GhostNGram.check_neverHalts c3465M c3465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3465t_closed)⟩
noncomputable def c3466M : Machine 4 := unpackMachine4 2597589357
noncomputable def c3466tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f730fd00cf4c33df0cf400f1303c430cc000c0f030cc333c0f1
noncomputable def c3466tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc3ff30f30ffbc3fe0cc3c303ecc0f8fcf20f3cb3cf2ff3c803fe
noncomputable def c3466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c3466tl c3466tr
noncomputable def c3466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c3466t⟩
theorem c3466tl_closed : every (GhostNGram.checkLocal c3466M c3466S 2) c3466tl.values = true := by
  decide +kernel
theorem c3466tr_closed : every (GhostNGram.checkLocal c3466M c3466S 2) c3466tr.values = true := by
  decide +kernel
theorem c3466t_closed : every (GhostNGram.checkLocal c3466M c3466S 2) c3466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c3466tl c3466tr (by decide +kernel) c3466tl_closed c3466tr_closed
noncomputable def c3466 : VerifiedNonhalting4 := ⟨c3466M,
  GhostNGram.check_neverHalts c3466M c3466S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3466t_closed)⟩
noncomputable def c3467M : Machine 4 := unpackMachine4 20517589357
noncomputable def c3467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf4cfd3f3033103c7ff00333f3000c3c30f3c0ccc
noncomputable def c3467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3ffffff0fcf3ffcfcf3e0ff8ff203c8cf230f8c3f
noncomputable def c3467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3467tl c3467tr
noncomputable def c3467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3467t⟩
theorem c3467tl_closed : every (GhostNGram.checkLocal c3467M c3467S 1) c3467tl.values = true := by
  decide +kernel
theorem c3467tr_closed : every (GhostNGram.checkLocal c3467M c3467S 1) c3467tr.values = true := by
  decide +kernel
theorem c3467t_closed : every (GhostNGram.checkLocal c3467M c3467S 1) c3467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3467tl c3467tr (by decide +kernel) c3467tl_closed c3467tr_closed
noncomputable def c3467 : VerifiedNonhalting4 := ⟨c3467M,
  GhostNGram.check_neverHalts c3467M c3467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3467t_closed)⟩
noncomputable def c3468M : Machine 4 := unpackMachine4 166389357
noncomputable def c3468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d3330fcc03c7cf000c3c30fcc3ff0
noncomputable def c3468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330f8f3e0ff80f233f43fd3ff43f2
noncomputable def c3468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3468tl c3468tr
noncomputable def c3468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3468t⟩
theorem c3468tl_closed : every (GhostNGram.checkLocal c3468M c3468S 1) c3468tl.values = true := by
  decide +kernel
theorem c3468tr_closed : every (GhostNGram.checkLocal c3468M c3468S 1) c3468tr.values = true := by
  decide +kernel
theorem c3468t_closed : every (GhostNGram.checkLocal c3468M c3468S 1) c3468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3468tl c3468tr (by decide +kernel) c3468tl_closed c3468tr_closed
noncomputable def c3468 : VerifiedNonhalting4 := ⟨c3468M,
  GhostNGram.check_neverHalts c3468M c3468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3468t_closed)⟩
noncomputable def c3469M : Machine 4 := unpackMachine4 230389357
noncomputable def c3469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f0c3330fccf3c3ff000c3c30fcc0c0c
noncomputable def c3469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33cf80fe0ff80f20cf4cfd3ff4c3e
noncomputable def c3469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c3469tl c3469tr
noncomputable def c3469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3469t⟩
theorem c3469tl_closed : every (GhostNGram.checkLocal c3469M c3469S 1) c3469tl.values = true := by
  decide +kernel
theorem c3469tr_closed : every (GhostNGram.checkLocal c3469M c3469S 1) c3469tr.values = true := by
  decide +kernel
theorem c3469t_closed : every (GhostNGram.checkLocal c3469M c3469S 1) c3469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c3469tl c3469tr (by decide +kernel) c3469tl_closed c3469tr_closed
noncomputable def c3469 : VerifiedNonhalting4 := ⟨c3469M,
  GhostNGram.check_neverHalts c3469M c3469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3469t_closed)⟩
noncomputable def c3470M : Machine 4 := unpackMachine4 422389357
noncomputable def c3470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f33ff03333f3000c3c300cc3cf0
noncomputable def c3470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf3e0ff80f20cf4cfd3ff4c3e
noncomputable def c3470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3470tl c3470tr
noncomputable def c3470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3470t⟩
theorem c3470tl_closed : every (GhostNGram.checkLocal c3470M c3470S 1) c3470tl.values = true := by
  decide +kernel
theorem c3470tr_closed : every (GhostNGram.checkLocal c3470M c3470S 1) c3470tr.values = true := by
  decide +kernel
theorem c3470t_closed : every (GhostNGram.checkLocal c3470M c3470S 1) c3470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3470tl c3470tr (by decide +kernel) c3470tl_closed c3470tr_closed
noncomputable def c3470 : VerifiedNonhalting4 := ⟨c3470M,
  GhostNGram.check_neverHalts c3470M c3470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3470t_closed)⟩
noncomputable def c3471M : Machine 4 := unpackMachine4 550389357
noncomputable def c3471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d3330fcc03c7cf000c3c30fcc3ff0
noncomputable def c3471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3fe030cc3e3ff433203c8f3e
noncomputable def c3471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3471tl c3471tr
noncomputable def c3471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3471t⟩
theorem c3471tl_closed : every (GhostNGram.checkLocal c3471M c3471S 1) c3471tl.values = true := by
  decide +kernel
theorem c3471tr_closed : every (GhostNGram.checkLocal c3471M c3471S 1) c3471tr.values = true := by
  decide +kernel
theorem c3471t_closed : every (GhostNGram.checkLocal c3471M c3471S 1) c3471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3471tl c3471tr (by decide +kernel) c3471tl_closed c3471tr_closed
noncomputable def c3471 : VerifiedNonhalting4 := ⟨c3471M,
  GhostNGram.check_neverHalts c3471M c3471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3471t_closed)⟩
noncomputable def c3472M : Machine 4 := unpackMachine4 614389357
noncomputable def c3472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d3330fcc03c7cf000c3c30fcc3ff0
noncomputable def c3472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0030c0cf3e3ff40f230f83fe
noncomputable def c3472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3472tl c3472tr
noncomputable def c3472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3472t⟩
theorem c3472tl_closed : every (GhostNGram.checkLocal c3472M c3472S 1) c3472tl.values = true := by
  decide +kernel
theorem c3472tr_closed : every (GhostNGram.checkLocal c3472M c3472S 1) c3472tr.values = true := by
  decide +kernel
theorem c3472t_closed : every (GhostNGram.checkLocal c3472M c3472S 1) c3472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3472tl c3472tr (by decide +kernel) c3472tl_closed c3472tr_closed
noncomputable def c3472 : VerifiedNonhalting4 := ⟨c3472M,
  GhostNGram.check_neverHalts c3472M c3472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3472t_closed)⟩
noncomputable def c3473M : Machine 4 := unpackMachine4 742389357
noncomputable def c3473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccf3e0ff80f233f4ffd30f80f13330fccf3c0030f0c3f30ffc033d
noncomputable def c3473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3473t⟩
theorem c3473t_closed : every (GhostNGram.checkLocal c3473M c3473S 1) c3473t.values = true := by
  decide +kernel
noncomputable def c3473 : VerifiedNonhalting4 := ⟨c3473M,
  GhostNGram.check_neverHalts c3473M c3473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3473t_closed)⟩
noncomputable def c3474M : Machine 4 := unpackMachine4 806389357
noncomputable def c3474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccf3e0ff80f233f4ffd30f80f13330fccf3c0030f0c3f30ffc033d
noncomputable def c3474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3474t⟩
theorem c3474t_closed : every (GhostNGram.checkLocal c3474M c3474S 1) c3474t.values = true := by
  decide +kernel
noncomputable def c3474 : VerifiedNonhalting4 := ⟨c3474M,
  GhostNGram.check_neverHalts c3474M c3474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3474t_closed)⟩
noncomputable def c3475M : Machine 4 := unpackMachine4 870389357
noncomputable def c3475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff300f1f333f0c3330fccf033ff03033f3000c3c30f3c0f0c
noncomputable def c3475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0fcccfe3cf80fe0ff8ffd03c8f3d30f433d33f4c3e
noncomputable def c3475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c3475tl c3475tr
noncomputable def c3475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3475t⟩
theorem c3475tl_closed : every (GhostNGram.checkLocal c3475M c3475S 1) c3475tl.values = true := by
  decide +kernel
theorem c3475tr_closed : every (GhostNGram.checkLocal c3475M c3475S 1) c3475tr.values = true := by
  decide +kernel
theorem c3475t_closed : every (GhostNGram.checkLocal c3475M c3475S 1) c3475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c3475tl c3475tr (by decide +kernel) c3475tl_closed c3475tr_closed
noncomputable def c3475 : VerifiedNonhalting4 := ⟨c3475M,
  GhostNGram.check_neverHalts c3475M c3475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3475t_closed)⟩
noncomputable def c3476M : Machine 4 := unpackMachine4 1062389357
noncomputable def c3476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf13f33fcc3330f0cfc33ccc30303f0ffc3f3000c3c30f3c3c0c
noncomputable def c3476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83f333f8f3e03f83fe03c8cfd3ff433d00f4c3d3cf4c3e
noncomputable def c3476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3476tl c3476tr
noncomputable def c3476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3476t⟩
theorem c3476tl_closed : every (GhostNGram.checkLocal c3476M c3476S 1) c3476tl.values = true := by
  decide +kernel
theorem c3476tr_closed : every (GhostNGram.checkLocal c3476M c3476S 1) c3476tr.values = true := by
  decide +kernel
theorem c3476t_closed : every (GhostNGram.checkLocal c3476M c3476S 1) c3476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3476tl c3476tr (by decide +kernel) c3476tl_closed c3476tr_closed
noncomputable def c3476 : VerifiedNonhalting4 := ⟨c3476M,
  GhostNGram.check_neverHalts c3476M c3476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3476t_closed)⟩
noncomputable def c3477M : Machine 4 := unpackMachine4 1126389357
noncomputable def c3477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff300f1f333f0c3330fccf033ff03033f3000c3c30f3c0f0c
noncomputable def c3477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83f333f8f3e03f83fe03c8cfd3ff433d00f4c3d3cf4c3e
noncomputable def c3477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3477tl c3477tr
noncomputable def c3477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3477t⟩
theorem c3477tl_closed : every (GhostNGram.checkLocal c3477M c3477S 1) c3477tl.values = true := by
  decide +kernel
theorem c3477tr_closed : every (GhostNGram.checkLocal c3477M c3477S 1) c3477tr.values = true := by
  decide +kernel
theorem c3477t_closed : every (GhostNGram.checkLocal c3477M c3477S 1) c3477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3477tl c3477tr (by decide +kernel) c3477tl_closed c3477tr_closed
noncomputable def c3477 : VerifiedNonhalting4 := ⟨c3477M,
  GhostNGram.check_neverHalts c3477M c3477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3477t_closed)⟩
noncomputable def c3478M : Machine 4 := unpackMachine4 1190389357
noncomputable def c3478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ccc3f33cf000c3c30fcc3ff0
noncomputable def c3478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3e0ff83f233f4ffd03c8c3e
noncomputable def c3478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c3478tl c3478tr
noncomputable def c3478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3478t⟩
theorem c3478tl_closed : every (GhostNGram.checkLocal c3478M c3478S 1) c3478tl.values = true := by
  decide +kernel
theorem c3478tr_closed : every (GhostNGram.checkLocal c3478M c3478S 1) c3478tr.values = true := by
  decide +kernel
theorem c3478t_closed : every (GhostNGram.checkLocal c3478M c3478S 1) c3478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c3478tl c3478tr (by decide +kernel) c3478tl_closed c3478tr_closed
noncomputable def c3478 : VerifiedNonhalting4 := ⟨c3478M,
  GhostNGram.check_neverHalts c3478M c3478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3478t_closed)⟩
noncomputable def c3479M : Machine 4 := unpackMachine4 1254389357
noncomputable def c3479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccf3e0ff80f233f4ffd30f80f13330fccf3c0030f0c3f30ffc033d
noncomputable def c3479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3479t⟩
theorem c3479t_closed : every (GhostNGram.checkLocal c3479M c3479S 1) c3479t.values = true := by
  decide +kernel
noncomputable def c3479 : VerifiedNonhalting4 := ⟨c3479M,
  GhostNGram.check_neverHalts c3479M c3479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3479t_closed)⟩
noncomputable def c3480M : Machine 4 := unpackMachine4 3875989377
noncomputable def c3480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f4ccc3f300f133c0ff000c0c30f0c0c0c
noncomputable def c3480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf03f83fe033cc3e0ff43c200f833e
noncomputable def c3480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3480tl c3480tr
noncomputable def c3480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3480t⟩
theorem c3480tl_closed : every (GhostNGram.checkLocal c3480M c3480S 1) c3480tl.values = true := by
  decide +kernel
theorem c3480tr_closed : every (GhostNGram.checkLocal c3480M c3480S 1) c3480tr.values = true := by
  decide +kernel
theorem c3480t_closed : every (GhostNGram.checkLocal c3480M c3480S 1) c3480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3480tl c3480tr (by decide +kernel) c3480tl_closed c3480tr_closed
noncomputable def c3480 : VerifiedNonhalting4 := ⟨c3480M,
  GhostNGram.check_neverHalts c3480M c3480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3480t_closed)⟩
noncomputable def c3481M : Machine 4 := unpackMachine4 15395989377
noncomputable def c3481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d03f4ccc3f300f133c0ff000c0c30f0c0c0c
noncomputable def c3481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc0fe0ff80ff00f8c3e0ff4ffd0f0833e
noncomputable def c3481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3481tl c3481tr
noncomputable def c3481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3481t⟩
theorem c3481tl_closed : every (GhostNGram.checkLocal c3481M c3481S 1) c3481tl.values = true := by
  decide +kernel
theorem c3481tr_closed : every (GhostNGram.checkLocal c3481M c3481S 1) c3481tr.values = true := by
  decide +kernel
theorem c3481t_closed : every (GhostNGram.checkLocal c3481M c3481S 1) c3481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3481tl c3481tr (by decide +kernel) c3481tl_closed c3481tr_closed
noncomputable def c3481 : VerifiedNonhalting4 := ⟨c3481M,
  GhostNGram.check_neverHalts c3481M c3481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3481t_closed)⟩
noncomputable def c3482M : Machine 4 := unpackMachine4 16675989377
noncomputable def c3482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff300f13333ccc3f30ff0ffc0cf000c3c30f3c3c0c
noncomputable def c3482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffccfe0ff8ffe30f833e0ff4ffd0f08f3e
noncomputable def c3482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3482tl c3482tr
noncomputable def c3482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3482t⟩
theorem c3482tl_closed : every (GhostNGram.checkLocal c3482M c3482S 1) c3482tl.values = true := by
  decide +kernel
theorem c3482tr_closed : every (GhostNGram.checkLocal c3482M c3482S 1) c3482tr.values = true := by
  decide +kernel
theorem c3482t_closed : every (GhostNGram.checkLocal c3482M c3482S 1) c3482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3482tl c3482tr (by decide +kernel) c3482tl_closed c3482tr_closed
noncomputable def c3482 : VerifiedNonhalting4 := ⟨c3482M,
  GhostNGram.check_neverHalts c3482M c3482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3482t_closed)⟩
noncomputable def c3483M : Machine 4 := unpackMachine4 100789377
noncomputable def c3483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfccff30cccffc3c0cf333cf00fc00f000c3c3033c0ff0
noncomputable def c3483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83033cf8cfe0ff83c230f83fd0fc4cfd3ff433e
noncomputable def c3483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3483tl c3483tr
noncomputable def c3483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3483t⟩
theorem c3483tl_closed : every (GhostNGram.checkLocal c3483M c3483S 1) c3483tl.values = true := by
  decide +kernel
theorem c3483tr_closed : every (GhostNGram.checkLocal c3483M c3483S 1) c3483tr.values = true := by
  decide +kernel
theorem c3483t_closed : every (GhostNGram.checkLocal c3483M c3483S 1) c3483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3483tl c3483tr (by decide +kernel) c3483tl_closed c3483tr_closed
noncomputable def c3483 : VerifiedNonhalting4 := ⟨c3483M,
  GhostNGram.check_neverHalts c3483M c3483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3483t_closed)⟩
noncomputable def c3484M : Machine 4 := unpackMachine4 164789377
noncomputable def c3484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff300f13333ccc3f30ff0ffc0cf000c3c30f3c3c0c
noncomputable def c3484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0c0cf3e33f83fe0f08c3e33f43fd3ff433e
noncomputable def c3484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3484tl c3484tr
noncomputable def c3484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3484t⟩
theorem c3484tl_closed : every (GhostNGram.checkLocal c3484M c3484S 1) c3484tl.values = true := by
  decide +kernel
theorem c3484tr_closed : every (GhostNGram.checkLocal c3484M c3484S 1) c3484tr.values = true := by
  decide +kernel
theorem c3484t_closed : every (GhostNGram.checkLocal c3484M c3484S 1) c3484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3484tl c3484tr (by decide +kernel) c3484tl_closed c3484tr_closed
noncomputable def c3484 : VerifiedNonhalting4 := ⟨c3484M,
  GhostNGram.check_neverHalts c3484M c3484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3484t_closed)⟩
noncomputable def c3485M : Machine 4 := unpackMachine4 228789377
noncomputable def c3485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3030cf83fe0f083fd0308c3e03c4ccc3f30cf000c3c303fc0cfd
noncomputable def c3485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3485t⟩
theorem c3485t_closed : every (GhostNGram.checkLocal c3485M c3485S 1) c3485t.values = true := by
  decide +kernel
noncomputable def c3485 : VerifiedNonhalting4 := ⟨c3485M,
  GhostNGram.check_neverHalts c3485M c3485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3485t_closed)⟩
noncomputable def c3486M : Machine 4 := unpackMachine4 420789377
noncomputable def c3486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3fc3ff03330cf000c3c30fcc3cf0
noncomputable def c3486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3030cf8f3e0ff83c233f43fd3ff4c3e
noncomputable def c3486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3486tl c3486tr
noncomputable def c3486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3486t⟩
theorem c3486tl_closed : every (GhostNGram.checkLocal c3486M c3486S 1) c3486tl.values = true := by
  decide +kernel
theorem c3486tr_closed : every (GhostNGram.checkLocal c3486M c3486S 1) c3486tr.values = true := by
  decide +kernel
theorem c3486t_closed : every (GhostNGram.checkLocal c3486M c3486S 1) c3486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3486tl c3486tr (by decide +kernel) c3486tl_closed c3486tr_closed
noncomputable def c3486 : VerifiedNonhalting4 := ⟨c3486M,
  GhostNGram.check_neverHalts c3486M c3486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3486t_closed)⟩
noncomputable def c3487M : Machine 4 := unpackMachine4 548789377
noncomputable def c3487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7ff03330fcc33c3cf000c3c30fcc0ff0
noncomputable def c3487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cf3e0ff80030f08c3e0ff4ffd000833e
noncomputable def c3487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3487tl c3487tr
noncomputable def c3487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3487t⟩
theorem c3487tl_closed : every (GhostNGram.checkLocal c3487M c3487S 1) c3487tl.values = true := by
  decide +kernel
theorem c3487tr_closed : every (GhostNGram.checkLocal c3487M c3487S 1) c3487tr.values = true := by
  decide +kernel
theorem c3487t_closed : every (GhostNGram.checkLocal c3487M c3487S 1) c3487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3487tl c3487tr (by decide +kernel) c3487tl_closed c3487tr_closed
noncomputable def c3487 : VerifiedNonhalting4 := ⟨c3487M,
  GhostNGram.check_neverHalts c3487M c3487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3487t_closed)⟩
noncomputable def c3488M : Machine 4 := unpackMachine4 612789377
noncomputable def c3488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7ff03330fcc33c3cf000c3c30fcc0ff0
noncomputable def c3488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033cf83fe000cc3e0ff4ffd0f0833e
noncomputable def c3488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3488tl c3488tr
noncomputable def c3488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3488t⟩
theorem c3488tl_closed : every (GhostNGram.checkLocal c3488M c3488S 1) c3488tl.values = true := by
  decide +kernel
theorem c3488tr_closed : every (GhostNGram.checkLocal c3488M c3488S 1) c3488tr.values = true := by
  decide +kernel
theorem c3488t_closed : every (GhostNGram.checkLocal c3488M c3488S 1) c3488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3488tl c3488tr (by decide +kernel) c3488tl_closed c3488tr_closed
noncomputable def c3488 : VerifiedNonhalting4 := ⟨c3488M,
  GhostNGram.check_neverHalts c3488M c3488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3488t_closed)⟩
noncomputable def c3489M : Machine 4 := unpackMachine4 740789377
noncomputable def c3489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff833330f83fd0f0833e03c4ccc3f30cf000c3c303fc0cfd
noncomputable def c3489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3489t⟩
theorem c3489t_closed : every (GhostNGram.checkLocal c3489M c3489S 1) c3489t.values = true := by
  decide +kernel
noncomputable def c3489 : VerifiedNonhalting4 := ⟨c3489M,
  GhostNGram.check_neverHalts c3489M c3489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3489t_closed)⟩
noncomputable def c3490M : Machine 4 := unpackMachine4 804789377
noncomputable def c3490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfd33c4ff1ff33ccc3f300f1f030ff0ffc0cf000c3c30f3c0ccc
noncomputable def c3490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83330ffbf3ef3f8ffe0cf8c3ef0fbffd0ff4ffd0f08f3e
noncomputable def c3490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3490tl c3490tr
noncomputable def c3490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3490t⟩
theorem c3490tl_closed : every (GhostNGram.checkLocal c3490M c3490S 1) c3490tl.values = true := by
  decide +kernel
theorem c3490tr_closed : every (GhostNGram.checkLocal c3490M c3490S 1) c3490tr.values = true := by
  decide +kernel
theorem c3490t_closed : every (GhostNGram.checkLocal c3490M c3490S 1) c3490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3490tl c3490tr (by decide +kernel) c3490tl_closed c3490tr_closed
noncomputable def c3490 : VerifiedNonhalting4 := ⟨c3490M,
  GhostNGram.check_neverHalts c3490M c3490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3490t_closed)⟩
noncomputable def c3491M : Machine 4 := unpackMachine4 1060789377
noncomputable def c3491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccc3f33f0cffc3c0c3330cf0f3c3f3000c3c3003c0ff0
noncomputable def c3491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0ccccfe0cf8f3e0ff8ffd0f08cfd03c43f10ff4c3e
noncomputable def c3491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c3491tl c3491tr
noncomputable def c3491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3491t⟩
theorem c3491tl_closed : every (GhostNGram.checkLocal c3491M c3491S 1) c3491tl.values = true := by
  decide +kernel
theorem c3491tr_closed : every (GhostNGram.checkLocal c3491M c3491S 1) c3491tr.values = true := by
  decide +kernel
theorem c3491t_closed : every (GhostNGram.checkLocal c3491M c3491S 1) c3491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c3491tl c3491tr (by decide +kernel) c3491tl_closed c3491tr_closed
noncomputable def c3491 : VerifiedNonhalting4 := ⟨c3491M,
  GhostNGram.check_neverHalts c3491M c3491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3491t_closed)⟩
noncomputable def c3492M : Machine 4 := unpackMachine4 1124789377
noncomputable def c3492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3fc3ff03330cf000c3c30fcc3cf0
noncomputable def c3492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330cf8f3e0ff83c233f43fd3ff4c3e
noncomputable def c3492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3492tl c3492tr
noncomputable def c3492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3492t⟩
theorem c3492tl_closed : every (GhostNGram.checkLocal c3492M c3492S 1) c3492tl.values = true := by
  decide +kernel
theorem c3492tr_closed : every (GhostNGram.checkLocal c3492M c3492S 1) c3492tr.values = true := by
  decide +kernel
theorem c3492t_closed : every (GhostNGram.checkLocal c3492M c3492S 1) c3492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3492tl c3492tr (by decide +kernel) c3492tl_closed c3492tr_closed
noncomputable def c3492 : VerifiedNonhalting4 := ⟨c3492M,
  GhostNGram.check_neverHalts c3492M c3492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3492t_closed)⟩
noncomputable def c3493M : Machine 4 := unpackMachine4 1188789377
noncomputable def c3493tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7ff03330fcc33c3cf000c3c30fcc0ff0
noncomputable def c3493tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330cf8f3e0ff83c20ff4ffd0308c3e
noncomputable def c3493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3493tl c3493tr
noncomputable def c3493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3493t⟩
theorem c3493tl_closed : every (GhostNGram.checkLocal c3493M c3493S 1) c3493tl.values = true := by
  decide +kernel
theorem c3493tr_closed : every (GhostNGram.checkLocal c3493M c3493S 1) c3493tr.values = true := by
  decide +kernel
theorem c3493t_closed : every (GhostNGram.checkLocal c3493M c3493S 1) c3493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3493tl c3493tr (by decide +kernel) c3493tl_closed c3493tr_closed
noncomputable def c3493 : VerifiedNonhalting4 := ⟨c3493M,
  GhostNGram.check_neverHalts c3493M c3493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3493t_closed)⟩
noncomputable def c3494M : Machine 4 := unpackMachine4 1252789377
noncomputable def c3494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7ff03330fcc33c3cf000c3c30fcc0ff0
noncomputable def c3494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3fe0ccc0f330f833e0ff4ffd0f08f3e
noncomputable def c3494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3494tl c3494tr
noncomputable def c3494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3494t⟩
theorem c3494tl_closed : every (GhostNGram.checkLocal c3494M c3494S 1) c3494tl.values = true := by
  decide +kernel
theorem c3494tr_closed : every (GhostNGram.checkLocal c3494M c3494S 1) c3494tr.values = true := by
  decide +kernel
theorem c3494t_closed : every (GhostNGram.checkLocal c3494M c3494S 1) c3494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3494tl c3494tr (by decide +kernel) c3494tl_closed c3494tr_closed
noncomputable def c3494 : VerifiedNonhalting4 := ⟨c3494M,
  GhostNGram.check_neverHalts c3494M c3494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3494t_closed)⟩
noncomputable def c3495M : Machine 4 := unpackMachine4 3877589377
noncomputable def c3495tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf333ff03030ccc33c3cf000c0c30f0c0ff0
noncomputable def c3495tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff7cfd0ff73fd03f70fdff300f1c3c4cfd
noncomputable def c3495tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c3495tll c3495tlr
noncomputable def c3495trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf8c3e0cfb33effc803e0fcb3f23fcb03e
noncomputable def c3495trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cffec3f83fecffbffe
noncomputable def c3495tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c3495trl c3495trr
noncomputable def c3495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3495tl c3495tr
noncomputable def c3495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3495t⟩
theorem c3495tll_closed : every (GhostNGram.checkLocal c3495M c3495S 1) c3495tll.values = true := by
  decide +kernel
theorem c3495tlr_closed : every (GhostNGram.checkLocal c3495M c3495S 1) c3495tlr.values = true := by
  decide +kernel
theorem c3495tl_closed : every (GhostNGram.checkLocal c3495M c3495S 1) c3495tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c3495tll c3495tlr (by decide +kernel) c3495tll_closed c3495tlr_closed
theorem c3495trl_closed : every (GhostNGram.checkLocal c3495M c3495S 1) c3495trl.values = true := by
  decide +kernel
theorem c3495trr_closed : every (GhostNGram.checkLocal c3495M c3495S 1) c3495trr.values = true := by
  decide +kernel
theorem c3495tr_closed : every (GhostNGram.checkLocal c3495M c3495S 1) c3495tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c3495trl c3495trr (by decide +kernel) c3495trl_closed c3495trr_closed
theorem c3495t_closed : every (GhostNGram.checkLocal c3495M c3495S 1) c3495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3495tl c3495tr (by decide +kernel) c3495tl_closed c3495tr_closed
noncomputable def c3495 : VerifiedNonhalting4 := ⟨c3495M,
  GhostNGram.check_neverHalts c3495M c3495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3495t_closed)⟩
noncomputable def c3496M : Machine 4 := unpackMachine4 15397589377
noncomputable def c3496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1f0f4fcc3333cccff30ff0ffc0cf000c3c30f3c3c0c
noncomputable def c3496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3fe3cf8cfe3ff83f230f8ffdf3f43fdfff433e
noncomputable def c3496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3496tl c3496tr
noncomputable def c3496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3496t⟩
theorem c3496tl_closed : every (GhostNGram.checkLocal c3496M c3496S 1) c3496tl.values = true := by
  decide +kernel
theorem c3496tr_closed : every (GhostNGram.checkLocal c3496M c3496S 1) c3496tr.values = true := by
  decide +kernel
theorem c3496t_closed : every (GhostNGram.checkLocal c3496M c3496S 1) c3496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3496tl c3496tr (by decide +kernel) c3496tl_closed c3496tr_closed
noncomputable def c3496 : VerifiedNonhalting4 := ⟨c3496M,
  GhostNGram.check_neverHalts c3496M c3496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3496t_closed)⟩
noncomputable def c3497M : Machine 4 := unpackMachine4 16677589377
noncomputable def c3497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfdff33ccc3f300f1f030ff0ffc0cf000c3c30f3c0ccc
noncomputable def c3497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3ffbcfe0ffbffe3cfbc3e0cf83f23ff7ffd30fbf3e
noncomputable def c3497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3497tl c3497tr
noncomputable def c3497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3497t⟩
theorem c3497tl_closed : every (GhostNGram.checkLocal c3497M c3497S 1) c3497tl.values = true := by
  decide +kernel
theorem c3497tr_closed : every (GhostNGram.checkLocal c3497M c3497S 1) c3497tr.values = true := by
  decide +kernel
theorem c3497t_closed : every (GhostNGram.checkLocal c3497M c3497S 1) c3497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3497tl c3497tr (by decide +kernel) c3497tl_closed c3497tr_closed
noncomputable def c3497 : VerifiedNonhalting4 := ⟨c3497M,
  GhostNGram.check_neverHalts c3497M c3497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3497t_closed)⟩
noncomputable def c3498M : Machine 4 := unpackMachine4 102389377
noncomputable def c3498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc3f300cc003030c3333cf03fc3f3000c3c3033c3ff0
noncomputable def c3498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c3c30cf8f3e0ff83320fc8ffd33f43fd00c8c3e
noncomputable def c3498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3498tl c3498tr
noncomputable def c3498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3498t⟩
theorem c3498tl_closed : every (GhostNGram.checkLocal c3498M c3498S 1) c3498tl.values = true := by
  decide +kernel
theorem c3498tr_closed : every (GhostNGram.checkLocal c3498M c3498S 1) c3498tr.values = true := by
  decide +kernel
theorem c3498t_closed : every (GhostNGram.checkLocal c3498M c3498S 1) c3498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3498tl c3498tr (by decide +kernel) c3498tl_closed c3498tr_closed
noncomputable def c3498 : VerifiedNonhalting4 := ⟨c3498M,
  GhostNGram.check_neverHalts c3498M c3498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3498t_closed)⟩
noncomputable def c3499M : Machine 4 := unpackMachine4 166389377
noncomputable def c3499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c30cf83fe0fc8cfd0ff4c3e03c4ccc3f30cf000c3c303fc00fd
noncomputable def c3499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3499t⟩
theorem c3499t_closed : every (GhostNGram.checkLocal c3499M c3499S 1) c3499t.values = true := by
  decide +kernel
noncomputable def c3499 : VerifiedNonhalting4 := ⟨c3499M,
  GhostNGram.check_neverHalts c3499M c3499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3499t_closed)⟩
noncomputable def c3500M : Machine 4 := unpackMachine4 230389377
noncomputable def c3500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13030ccc3f30cf000c0c30f0c0ff0
noncomputable def c3500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30cf80fe0ff803e33f43fd0fc8c3e
noncomputable def c3500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3500tl c3500tr
noncomputable def c3500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3500t⟩
theorem c3500tl_closed : every (GhostNGram.checkLocal c3500M c3500S 1) c3500tl.values = true := by
  decide +kernel
theorem c3500tr_closed : every (GhostNGram.checkLocal c3500M c3500S 1) c3500tr.values = true := by
  decide +kernel
theorem c3500t_closed : every (GhostNGram.checkLocal c3500M c3500S 1) c3500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3500tl c3500tr (by decide +kernel) c3500tl_closed c3500tr_closed
noncomputable def c3500 : VerifiedNonhalting4 := ⟨c3500M,
  GhostNGram.check_neverHalts c3500M c3500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3500t_closed)⟩
noncomputable def c3501M : Machine 4 := unpackMachine4 422389377
noncomputable def c3501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f30ff0ffc0cccfcc0cf000c3c300cc3cf0
noncomputable def c3501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30cf8f3e0ff83f233f43fd3ff4c3e
noncomputable def c3501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3501tl c3501tr
noncomputable def c3501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3501t⟩
theorem c3501tl_closed : every (GhostNGram.checkLocal c3501M c3501S 1) c3501tl.values = true := by
  decide +kernel
theorem c3501tr_closed : every (GhostNGram.checkLocal c3501M c3501S 1) c3501tr.values = true := by
  decide +kernel
theorem c3501t_closed : every (GhostNGram.checkLocal c3501M c3501S 1) c3501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3501tl c3501tr (by decide +kernel) c3501tl_closed c3501tr_closed
noncomputable def c3501 : VerifiedNonhalting4 := ⟨c3501M,
  GhostNGram.check_neverHalts c3501M c3501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3501t_closed)⟩
noncomputable def c3502M : Machine 4 := unpackMachine4 550389377
noncomputable def c3502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7ff03330fcc33c3cf000c3c30fcc0ff0
noncomputable def c3502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cf3e0ff80c30fc8c3e0ff4ffd0cc833e
noncomputable def c3502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3502tl c3502tr
noncomputable def c3502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3502t⟩
theorem c3502tl_closed : every (GhostNGram.checkLocal c3502M c3502S 1) c3502tl.values = true := by
  decide +kernel
theorem c3502tr_closed : every (GhostNGram.checkLocal c3502M c3502S 1) c3502tr.values = true := by
  decide +kernel
theorem c3502t_closed : every (GhostNGram.checkLocal c3502M c3502S 1) c3502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3502tl c3502tr (by decide +kernel) c3502tl_closed c3502tr_closed
noncomputable def c3502 : VerifiedNonhalting4 := ⟨c3502M,
  GhostNGram.check_neverHalts c3502M c3502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3502t_closed)⟩
noncomputable def c3503M : Machine 4 := unpackMachine4 614389377
noncomputable def c3503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7ff03330fcc33c3cf000c3c30fcc0ff0
noncomputable def c3503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c3fe000c30330f833e0ff4ffd0fc8f3e
noncomputable def c3503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3503tl c3503tr
noncomputable def c3503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3503t⟩
theorem c3503tl_closed : every (GhostNGram.checkLocal c3503M c3503S 1) c3503tl.values = true := by
  decide +kernel
theorem c3503tr_closed : every (GhostNGram.checkLocal c3503M c3503S 1) c3503tr.values = true := by
  decide +kernel
theorem c3503t_closed : every (GhostNGram.checkLocal c3503M c3503S 1) c3503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3503tl c3503tr (by decide +kernel) c3503tl_closed c3503tr_closed
noncomputable def c3503 : VerifiedNonhalting4 := ⟨c3503M,
  GhostNGram.check_neverHalts c3503M c3503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3503t_closed)⟩
noncomputable def c3504M : Machine 4 := unpackMachine4 742389377
noncomputable def c3504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff83f330f83fd0fc833e03c4ccc3f30cf000c3c303fc0cfd
noncomputable def c3504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3504t⟩
theorem c3504t_closed : every (GhostNGram.checkLocal c3504M c3504S 1) c3504t.values = true := by
  decide +kernel
noncomputable def c3504 : VerifiedNonhalting4 := ⟨c3504M,
  GhostNGram.check_neverHalts c3504M c3504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3504t_closed)⟩
noncomputable def c3505M : Machine 4 := unpackMachine4 806389377
noncomputable def c3505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30cf83fe0fc83fd3ff4c3e03c4ccc3f30cf000c3c303fc0cfd
noncomputable def c3505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3505t⟩
theorem c3505t_closed : every (GhostNGram.checkLocal c3505M c3505S 1) c3505t.values = true := by
  decide +kernel
noncomputable def c3505 : VerifiedNonhalting4 := ⟨c3505M,
  GhostNGram.check_neverHalts c3505M c3505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3505t_closed)⟩
noncomputable def c3506M : Machine 4 := unpackMachine4 870389377
noncomputable def c3506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfccff33c0c3333cccf3c0ff000c3c3033c3ff0
noncomputable def c3506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0fccf3e33f83fe0fc8c3e33f43fd3ff433e
noncomputable def c3506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3506tl c3506tr
noncomputable def c3506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3506t⟩
theorem c3506tl_closed : every (GhostNGram.checkLocal c3506M c3506S 1) c3506tl.values = true := by
  decide +kernel
theorem c3506tr_closed : every (GhostNGram.checkLocal c3506M c3506S 1) c3506tr.values = true := by
  decide +kernel
theorem c3506t_closed : every (GhostNGram.checkLocal c3506M c3506S 1) c3506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3506tl c3506tr (by decide +kernel) c3506tl_closed c3506tr_closed
noncomputable def c3506 : VerifiedNonhalting4 := ⟨c3506M,
  GhostNGram.check_neverHalts c3506M c3506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3506t_closed)⟩
noncomputable def c3507M : Machine 4 := unpackMachine4 1062389377
noncomputable def c3507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f33fccf030cccf3303f03fc0cf000c3c30f3c3ff0
noncomputable def c3507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83f33cf8cfe0ff83f230f83fd0fc4cfd3ff433e
noncomputable def c3507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3507tl c3507tr
noncomputable def c3507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3507t⟩
theorem c3507tl_closed : every (GhostNGram.checkLocal c3507M c3507S 1) c3507tl.values = true := by
  decide +kernel
theorem c3507tr_closed : every (GhostNGram.checkLocal c3507M c3507S 1) c3507tr.values = true := by
  decide +kernel
theorem c3507t_closed : every (GhostNGram.checkLocal c3507M c3507S 1) c3507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3507tl c3507tr (by decide +kernel) c3507tl_closed c3507tr_closed
noncomputable def c3507 : VerifiedNonhalting4 := ⟨c3507M,
  GhostNGram.check_neverHalts c3507M c3507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3507t_closed)⟩
noncomputable def c3508M : Machine 4 := unpackMachine4 1126389377
noncomputable def c3508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff300f13333ccc3f30ff0ffc0cf000c3c30f3c3c0c
noncomputable def c3508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0fccf3e33f83fe0fc8c3e33f43fd3ff433e
noncomputable def c3508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3508tl c3508tr
noncomputable def c3508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3508t⟩
theorem c3508tl_closed : every (GhostNGram.checkLocal c3508M c3508S 1) c3508tl.values = true := by
  decide +kernel
theorem c3508tr_closed : every (GhostNGram.checkLocal c3508M c3508S 1) c3508tr.values = true := by
  decide +kernel
theorem c3508t_closed : every (GhostNGram.checkLocal c3508M c3508S 1) c3508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3508tl c3508tr (by decide +kernel) c3508tl_closed c3508tr_closed
noncomputable def c3508 : VerifiedNonhalting4 := ⟨c3508M,
  GhostNGram.check_neverHalts c3508M c3508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3508t_closed)⟩
noncomputable def c3509M : Machine 4 := unpackMachine4 1190389377
noncomputable def c3509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff83f330f83fd0fc833e03c4ccc3f30cf000c3c303fc0cfd
noncomputable def c3509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3509t⟩
theorem c3509t_closed : every (GhostNGram.checkLocal c3509M c3509S 1) c3509t.values = true := by
  decide +kernel
noncomputable def c3509 : VerifiedNonhalting4 := ⟨c3509M,
  GhostNGram.check_neverHalts c3509M c3509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3509t_closed)⟩
noncomputable def c3510M : Machine 4 := unpackMachine4 1254389377
noncomputable def c3510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff83f330f83fd0fc833e03c4ccc3f30cf000c3c303fc0cfd
noncomputable def c3510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3510t⟩
theorem c3510t_closed : every (GhostNGram.checkLocal c3510M c3510S 1) c3510t.values = true := by
  decide +kernel
noncomputable def c3510 : VerifiedNonhalting4 := ⟨c3510M,
  GhostNGram.check_neverHalts c3510M c3510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3510t_closed)⟩
noncomputable def c3511M : Machine 4 := unpackMachine4 1315349397
noncomputable def c3511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc7ff1f3c40f133c43f133330f0f033c3000c303003c3ccc
noncomputable def c3511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3fc0ffff8c0f0c3fcfe0ffbc3ef3f4c3e33f8ffe
noncomputable def c3511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3511tl c3511tr
noncomputable def c3511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3511t⟩
theorem c3511tl_closed : every (GhostNGram.checkLocal c3511M c3511S 1) c3511tl.values = true := by
  decide +kernel
theorem c3511tr_closed : every (GhostNGram.checkLocal c3511M c3511S 1) c3511tr.values = true := by
  decide +kernel
theorem c3511t_closed : every (GhostNGram.checkLocal c3511M c3511S 1) c3511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3511tl c3511tr (by decide +kernel) c3511tl_closed c3511tr_closed
noncomputable def c3511 : VerifiedNonhalting4 := ⟨c3511M,
  GhostNGram.check_neverHalts c3511M c3511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3511t_closed)⟩
noncomputable def c3512M : Machine 4 := unpackMachine4 2595349397
noncomputable def c3512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc3e0ff80f100c3c303330cfd
noncomputable def c3512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3512t⟩
theorem c3512t_closed : every (GhostNGram.checkLocal c3512M c3512S 1) c3512t.values = true := by
  decide +kernel
noncomputable def c3512 : VerifiedNonhalting4 := ⟨c3512M,
  GhostNGram.check_neverHalts c3512M c3512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3512t_closed)⟩
noncomputable def c3513M : Machine 4 := unpackMachine4 3876309397
noncomputable def c3513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f33ff03333f3000c3c300cc3cf0
noncomputable def c3513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf3e0ff83c233f4ffd0308c3e
noncomputable def c3513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3513tl c3513tr
noncomputable def c3513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3513t⟩
theorem c3513tl_closed : every (GhostNGram.checkLocal c3513M c3513S 1) c3513tl.values = true := by
  decide +kernel
theorem c3513tr_closed : every (GhostNGram.checkLocal c3513M c3513S 1) c3513tr.values = true := by
  decide +kernel
theorem c3513t_closed : every (GhostNGram.checkLocal c3513M c3513S 1) c3513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3513tl c3513tr (by decide +kernel) c3513tl_closed c3513tr_closed
noncomputable def c3513 : VerifiedNonhalting4 := ⟨c3513M,
  GhostNGram.check_neverHalts c3513M c3513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3513t_closed)⟩
noncomputable def c3514M : Machine 4 := unpackMachine4 3877909397
noncomputable def c3514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f133f7fccf330fcc03c4ff0f030cf000c3c300fc0ccc
noncomputable def c3514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cf0f0ff8ffe303f3f230fb0f2c0c80f20fc8cfe
noncomputable def c3514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3514tl c3514tr
noncomputable def c3514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3514t⟩
theorem c3514tl_closed : every (GhostNGram.checkLocal c3514M c3514S 1) c3514tl.values = true := by
  decide +kernel
theorem c3514tr_closed : every (GhostNGram.checkLocal c3514M c3514S 1) c3514tr.values = true := by
  decide +kernel
theorem c3514t_closed : every (GhostNGram.checkLocal c3514M c3514S 1) c3514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3514tl c3514tr (by decide +kernel) c3514tl_closed c3514tr_closed
noncomputable def c3514 : VerifiedNonhalting4 := ⟨c3514M,
  GhostNGram.check_neverHalts c3514M c3514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3514t_closed)⟩
noncomputable def c3515M : Machine 4 := unpackMachine4 5219349397
noncomputable def c3515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc30c3cc3e0ff800333300f100c3c300030cfd
noncomputable def c3515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3515t⟩
theorem c3515t_closed : every (GhostNGram.checkLocal c3515M c3515S 1) c3515t.values = true := by
  decide +kernel
noncomputable def c3515 : VerifiedNonhalting4 := ⟨c3515M,
  GhostNGram.check_neverHalts c3515M c3515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3515t_closed)⟩
noncomputable def c3516M : Machine 4 := unpackMachine4 5411349397
noncomputable def c3516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0c3c3fe000c0c303c4cfd00c3c303330c3e
noncomputable def c3516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3516t⟩
theorem c3516t_closed : every (GhostNGram.checkLocal c3516M c3516S 1) c3516t.values = true := by
  decide +kernel
noncomputable def c3516 : VerifiedNonhalting4 := ⟨c3516M,
  GhostNGram.check_neverHalts c3516M c3516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3516t_closed)⟩
noncomputable def c3517M : Machine 4 := unpackMachine4 5539349397
noncomputable def c3517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f33ff03333f3000c3c300cc3cf0
noncomputable def c3517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c0c30f0cf3e33f4ffd30f83fe
noncomputable def c3517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3517tl c3517tr
noncomputable def c3517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3517t⟩
theorem c3517tl_closed : every (GhostNGram.checkLocal c3517M c3517S 1) c3517tl.values = true := by
  decide +kernel
theorem c3517tr_closed : every (GhostNGram.checkLocal c3517M c3517S 1) c3517tr.values = true := by
  decide +kernel
theorem c3517t_closed : every (GhostNGram.checkLocal c3517M c3517S 1) c3517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3517tl c3517tr (by decide +kernel) c3517tl_closed c3517tr_closed
noncomputable def c3517 : VerifiedNonhalting4 := ⟨c3517M,
  GhostNGram.check_neverHalts c3517M c3517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3517t_closed)⟩
noncomputable def c3518M : Machine 4 := unpackMachine4 5731349397
noncomputable def c3518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3330fcc03c7cf000c3c30fcc3ff0
noncomputable def c3518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c0c30f0c00330f8f3e0ff8303
noncomputable def c3518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3518tl c3518tr
noncomputable def c3518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3518t⟩
theorem c3518tl_closed : every (GhostNGram.checkLocal c3518M c3518S 1) c3518tl.values = true := by
  decide +kernel
theorem c3518tr_closed : every (GhostNGram.checkLocal c3518M c3518S 1) c3518tr.values = true := by
  decide +kernel
theorem c3518t_closed : every (GhostNGram.checkLocal c3518M c3518S 1) c3518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3518tl c3518tr (by decide +kernel) c3518tl_closed c3518tr_closed
noncomputable def c3518 : VerifiedNonhalting4 := ⟨c3518M,
  GhostNGram.check_neverHalts c3518M c3518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3518t_closed)⟩
noncomputable def c3519M : Machine 4 := unpackMachine4 5987349397
noncomputable def c3519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f30f83fe03cc0f100c3c303330cfd
noncomputable def c3519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3519t⟩
theorem c3519t_closed : every (GhostNGram.checkLocal c3519M c3519S 1) c3519t.values = true := by
  decide +kernel
noncomputable def c3519 : VerifiedNonhalting4 := ⟨c3519M,
  GhostNGram.check_neverHalts c3519M c3519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3519t_closed)⟩
noncomputable def c3520M : Machine 4 := unpackMachine4 6051349397
noncomputable def c3520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fecff8cfdf3f4c3ef3300f100c3c3033330f1
noncomputable def c3520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cc0f0c3f30ff0cc0f3fffb03330cf0f3
noncomputable def c3520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3520tl c3520tr
noncomputable def c3520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3520t⟩
theorem c3520tl_closed : every (GhostNGram.checkLocal c3520M c3520S 1) c3520tl.values = true := by
  decide +kernel
theorem c3520tr_closed : every (GhostNGram.checkLocal c3520M c3520S 1) c3520tr.values = true := by
  decide +kernel
theorem c3520t_closed : every (GhostNGram.checkLocal c3520M c3520S 1) c3520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3520tl c3520tr (by decide +kernel) c3520tl_closed c3520tr_closed
noncomputable def c3520 : VerifiedNonhalting4 := ⟨c3520M,
  GhostNGram.check_neverHalts c3520M c3520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3520t_closed)⟩
noncomputable def c3521M : Machine 4 := unpackMachine4 6243349397
noncomputable def c3521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f4c3effc43f13fc4cfd33c7ccc03c7c0c00c3c303333cf1
noncomputable def c3521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3fc0fc3ccc0f0c3fffec0cc3fe33fbcfe3ff80f3
noncomputable def c3521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3521tl c3521tr
noncomputable def c3521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3521t⟩
theorem c3521tl_closed : every (GhostNGram.checkLocal c3521M c3521S 1) c3521tl.values = true := by
  decide +kernel
theorem c3521tr_closed : every (GhostNGram.checkLocal c3521M c3521S 1) c3521tr.values = true := by
  decide +kernel
theorem c3521t_closed : every (GhostNGram.checkLocal c3521M c3521S 1) c3521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3521tl c3521tr (by decide +kernel) c3521tl_closed c3521tr_closed
noncomputable def c3521 : VerifiedNonhalting4 := ⟨c3521M,
  GhostNGram.check_neverHalts c3521M c3521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3521t_closed)⟩
noncomputable def c3522M : Machine 4 := unpackMachine4 6371349397
noncomputable def c3522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30c3cc3e0ff80f33f300f100c3c303330cfd
noncomputable def c3522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3522t⟩
theorem c3522t_closed : every (GhostNGram.checkLocal c3522M c3522S 1) c3522t.values = true := by
  decide +kernel
noncomputable def c3522 : VerifiedNonhalting4 := ⟨c3522M,
  GhostNGram.check_neverHalts c3522M c3522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3522t_closed)⟩
noncomputable def c3523M : Machine 4 := unpackMachine4 7715349397
noncomputable def c3523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff830f30f8cfd3ff4f3e3f33ff03333f3000c3c30f3c00f1
noncomputable def c3523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3523t⟩
theorem c3523t_closed : every (GhostNGram.checkLocal c3523M c3523S 1) c3523t.values = true := by
  decide +kernel
noncomputable def c3523 : VerifiedNonhalting4 := ⟨c3523M,
  GhostNGram.check_neverHalts c3523M c3523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3523t_closed)⟩
noncomputable def c3524M : Machine 4 := unpackMachine4 8996789397
noncomputable def c3524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13330fcc00c7cf000c3c30fcc3ff0
noncomputable def c3524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c3fe003cc3e3ff4c023c08f3e
noncomputable def c3524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3524tl c3524tr
noncomputable def c3524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3524t⟩
theorem c3524tl_closed : every (GhostNGram.checkLocal c3524M c3524S 1) c3524tl.values = true := by
  decide +kernel
theorem c3524tr_closed : every (GhostNGram.checkLocal c3524M c3524S 1) c3524tr.values = true := by
  decide +kernel
theorem c3524t_closed : every (GhostNGram.checkLocal c3524M c3524S 1) c3524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3524tl c3524tr (by decide +kernel) c3524tl_closed c3524tr_closed
noncomputable def c3524 : VerifiedNonhalting4 := ⟨c3524M,
  GhostNGram.check_neverHalts c3524M c3524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3524t_closed)⟩
noncomputable def c3525M : Machine 4 := unpackMachine4 8998389397
noncomputable def c3525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133f4fcc00c4331f3c3ff000c3c30fcc0ccc
noncomputable def c3525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3fe0c3c0cf3fc8c3e30c8f3233c8f3e
noncomputable def c3525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3525tl c3525tr
noncomputable def c3525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3525t⟩
theorem c3525tl_closed : every (GhostNGram.checkLocal c3525M c3525S 1) c3525tl.values = true := by
  decide +kernel
theorem c3525tr_closed : every (GhostNGram.checkLocal c3525M c3525S 1) c3525tr.values = true := by
  decide +kernel
theorem c3525t_closed : every (GhostNGram.checkLocal c3525M c3525S 1) c3525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3525tl c3525tr (by decide +kernel) c3525tl_closed c3525tr_closed
noncomputable def c3525 : VerifiedNonhalting4 := ⟨c3525M,
  GhostNGram.check_neverHalts c3525M c3525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3525t_closed)⟩
noncomputable def c3526M : Machine 4 := unpackMachine4 10275509397
noncomputable def c3526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf3e0ff800233f4ffd30f8fccffc0cccfcc0030f0c0330f3c00f1
noncomputable def c3526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3526t⟩
theorem c3526t_closed : every (GhostNGram.checkLocal c3526M c3526S 1) c3526t.values = true := by
  decide +kernel
noncomputable def c3526 : VerifiedNonhalting4 := ⟨c3526M,
  GhostNGram.check_neverHalts c3526M c3526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3526t_closed)⟩
noncomputable def c3527M : Machine 4 := unpackMachine4 10276309397
noncomputable def c3527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3cf83fe0008cfd3ff4c3e3f33ff03333f3000c3c30f3c00f1
noncomputable def c3527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3527t⟩
theorem c3527t_closed : every (GhostNGram.checkLocal c3527M c3527S 1) c3527t.values = true := by
  decide +kernel
noncomputable def c3527 : VerifiedNonhalting4 := ⟨c3527M,
  GhostNGram.check_neverHalts c3527M c3527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3527t_closed)⟩
noncomputable def c3528M : Machine 4 := unpackMachine4 10277909397
noncomputable def c3528tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fccf330fccfc33ff0f030cccf3c3f3003c3c3000c0c303cc03f0
noncomputable def c3528tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f303c30f0ff8f3e33f8ffe00f80320fc8cfd0fc40fd3ff4c3e
noncomputable def c3528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3528tl c3528tr
noncomputable def c3528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3528t⟩
theorem c3528tl_closed : every (GhostNGram.checkLocal c3528M c3528S 1) c3528tl.values = true := by
  decide +kernel
theorem c3528tr_closed : every (GhostNGram.checkLocal c3528M c3528S 1) c3528tr.values = true := by
  decide +kernel
theorem c3528t_closed : every (GhostNGram.checkLocal c3528M c3528S 1) c3528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3528tl c3528tr (by decide +kernel) c3528tl_closed c3528tr_closed
noncomputable def c3528 : VerifiedNonhalting4 := ⟨c3528M,
  GhostNGram.check_neverHalts c3528M c3528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3528t_closed)⟩
noncomputable def c3529M : Machine 4 := unpackMachine4 11619349397
noncomputable def c3529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c3fe000cc3e33f4ffd3cf8fccffc0cccfcc0030f0c0330f3c00f1
noncomputable def c3529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3529t⟩
theorem c3529t_closed : every (GhostNGram.checkLocal c3529M c3529S 1) c3529t.values = true := by
  decide +kernel
noncomputable def c3529 : VerifiedNonhalting4 := ⟨c3529M,
  GhostNGram.check_neverHalts c3529M c3529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3529t_closed)⟩
noncomputable def c3530M : Machine 4 := unpackMachine4 11811349397
noncomputable def c3530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4fcc03c4cfdf3c3ff000c3c30fcc0ccc
noncomputable def c3530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c00f0c3c0cf0c0c0c33cf83fe000c3c3
noncomputable def c3530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3530tl c3530tr
noncomputable def c3530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3530t⟩
theorem c3530tl_closed : every (GhostNGram.checkLocal c3530M c3530S 1) c3530tl.values = true := by
  decide +kernel
theorem c3530tr_closed : every (GhostNGram.checkLocal c3530M c3530S 1) c3530tr.values = true := by
  decide +kernel
theorem c3530t_closed : every (GhostNGram.checkLocal c3530M c3530S 1) c3530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3530tl c3530tr (by decide +kernel) c3530tl_closed c3530tr_closed
noncomputable def c3530 : VerifiedNonhalting4 := ⟨c3530M,
  GhostNGram.check_neverHalts c3530M c3530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3530t_closed)⟩
noncomputable def c3531M : Machine 4 := unpackMachine4 11939349397
noncomputable def c3531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f0ff800330f8cfd3ff4f3e3f33ff03333f3000c3c30f3c00f1
noncomputable def c3531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3531t⟩
theorem c3531t_closed : every (GhostNGram.checkLocal c3531M c3531S 1) c3531t.values = true := by
  decide +kernel
noncomputable def c3531 : VerifiedNonhalting4 := ⟨c3531M,
  GhostNGram.check_neverHalts c3531M c3531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3531t_closed)⟩
noncomputable def c3532M : Machine 4 := unpackMachine4 12131349397
noncomputable def c3532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f0ff800330f8cfd3ff4f3e3f33ff03333f3000c3c30f3c00f1
noncomputable def c3532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3532t⟩
theorem c3532t_closed : every (GhostNGram.checkLocal c3532M c3532S 1) c3532t.values = true := by
  decide +kernel
noncomputable def c3532 : VerifiedNonhalting4 := ⟨c3532M,
  GhostNGram.check_neverHalts c3532M c3532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3532t_closed)⟩
noncomputable def c3533M : Machine 4 := unpackMachine4 12451349397
noncomputable def c3533tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f30cccf333cf000c3c30fcc3ff0
noncomputable def c3533tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff8c3e3cf8ffd03c4cfdf3f7ffd
noncomputable def c3533tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c3533tll c3533tlr
noncomputable def c3533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33c30f303fc0f3c3fff3fccfcf3f0cfffe00ccc333ccc00f
noncomputable def c3533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3533tl c3533tr
noncomputable def c3533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3533t⟩
theorem c3533tll_closed : every (GhostNGram.checkLocal c3533M c3533S 1) c3533tll.values = true := by
  decide +kernel
theorem c3533tlr_closed : every (GhostNGram.checkLocal c3533M c3533S 1) c3533tlr.values = true := by
  decide +kernel
theorem c3533tl_closed : every (GhostNGram.checkLocal c3533M c3533S 1) c3533tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c3533tll c3533tlr (by decide +kernel) c3533tll_closed c3533tlr_closed
theorem c3533tr_closed : every (GhostNGram.checkLocal c3533M c3533S 1) c3533tr.values = true := by
  decide +kernel
theorem c3533t_closed : every (GhostNGram.checkLocal c3533M c3533S 1) c3533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3533tl c3533tr (by decide +kernel) c3533tl_closed c3533tr_closed
noncomputable def c3533 : VerifiedNonhalting4 := ⟨c3533M,
  GhostNGram.check_neverHalts c3533M c3533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3533t_closed)⟩
noncomputable def c3534M : Machine 4 := unpackMachine4 12579349397
noncomputable def c3534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcc03c7cccfc30ccc3f33cf0ffc3f3000c3c3003c3c0c
noncomputable def c3534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cf0f00cc00f303ccfe0ff8c3e33f4ffd3cf8ffe
noncomputable def c3534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3534tl c3534tr
noncomputable def c3534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3534t⟩
theorem c3534tl_closed : every (GhostNGram.checkLocal c3534M c3534S 1) c3534tl.values = true := by
  decide +kernel
theorem c3534tr_closed : every (GhostNGram.checkLocal c3534M c3534S 1) c3534tr.values = true := by
  decide +kernel
theorem c3534t_closed : every (GhostNGram.checkLocal c3534M c3534S 1) c3534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3534tl c3534tr (by decide +kernel) c3534tl_closed c3534tr_closed
noncomputable def c3534 : VerifiedNonhalting4 := ⟨c3534M,
  GhostNGram.check_neverHalts c3534M c3534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3534t_closed)⟩
noncomputable def c3535M : Machine 4 := unpackMachine4 12643349397
noncomputable def c3535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f0ff803330f8cfd3ff4f3e3f33ff03333f3000c3c30f3c00f1
noncomputable def c3535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3535t⟩
theorem c3535t_closed : every (GhostNGram.checkLocal c3535M c3535S 1) c3535t.values = true := by
  decide +kernel
noncomputable def c3535 : VerifiedNonhalting4 := ⟨c3535M,
  GhostNGram.check_neverHalts c3535M c3535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3535t_closed)⟩
noncomputable def c3536M : Machine 4 := unpackMachine4 12771349397
noncomputable def c3536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ccc3f33cf000c3c30fcc3ff0
noncomputable def c3536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c0f30fcc3fe3ff4c3e3cf8033
noncomputable def c3536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3536tl c3536tr
noncomputable def c3536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3536t⟩
theorem c3536tl_closed : every (GhostNGram.checkLocal c3536M c3536S 1) c3536tl.values = true := by
  decide +kernel
theorem c3536tr_closed : every (GhostNGram.checkLocal c3536M c3536S 1) c3536tr.values = true := by
  decide +kernel
theorem c3536t_closed : every (GhostNGram.checkLocal c3536M c3536S 1) c3536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3536tl c3536tr (by decide +kernel) c3536tl_closed c3536tr_closed
noncomputable def c3536 : VerifiedNonhalting4 := ⟨c3536M,
  GhostNGram.check_neverHalts c3536M c3536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3536t_closed)⟩
noncomputable def c3537M : Machine 4 := unpackMachine4 14116309397
noncomputable def c3537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcccf3c0ff0ffc3f3000c3c300cc0cf0
noncomputable def c3537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f30f8f3e0ff8ffd03c4cfd0ff43c2
noncomputable def c3537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c3537tl c3537tr
noncomputable def c3537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3537t⟩
theorem c3537tl_closed : every (GhostNGram.checkLocal c3537M c3537S 1) c3537tl.values = true := by
  decide +kernel
theorem c3537tr_closed : every (GhostNGram.checkLocal c3537M c3537S 1) c3537tr.values = true := by
  decide +kernel
theorem c3537t_closed : every (GhostNGram.checkLocal c3537M c3537S 1) c3537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c3537tl c3537tr (by decide +kernel) c3537tl_closed c3537tr_closed
noncomputable def c3537 : VerifiedNonhalting4 := ⟨c3537M,
  GhostNGram.check_neverHalts c3537M c3537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3537t_closed)⟩
noncomputable def c3538M : Machine 4 := unpackMachine4 14117909397
noncomputable def c3538tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f33fccf030cccf3303f03fc0cf000c3c30f3c3ff0
noncomputable def c3538tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3f0ff8ffe30fc3f230f83fd0fc4cfd3ff4cfe
noncomputable def c3538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3538tl c3538tr
noncomputable def c3538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3538t⟩
theorem c3538tl_closed : every (GhostNGram.checkLocal c3538M c3538S 1) c3538tl.values = true := by
  decide +kernel
theorem c3538tr_closed : every (GhostNGram.checkLocal c3538M c3538S 1) c3538tr.values = true := by
  decide +kernel
theorem c3538t_closed : every (GhostNGram.checkLocal c3538M c3538S 1) c3538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3538tl c3538tr (by decide +kernel) c3538tl_closed c3538tr_closed
noncomputable def c3538 : VerifiedNonhalting4 := ⟨c3538M,
  GhostNGram.check_neverHalts c3538M c3538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3538t_closed)⟩
noncomputable def c3539M : Machine 4 := unpackMachine4 15395349397
noncomputable def c3539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4cf1f3c7ccc00c3c3033300f1
noncomputable def c3539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcffe30fbc3e0ffbffe
noncomputable def c3539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3539tl c3539tr
noncomputable def c3539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3539t⟩
theorem c3539tl_closed : every (GhostNGram.checkLocal c3539M c3539S 1) c3539tl.values = true := by
  decide +kernel
theorem c3539tr_closed : every (GhostNGram.checkLocal c3539M c3539S 1) c3539tr.values = true := by
  decide +kernel
theorem c3539t_closed : every (GhostNGram.checkLocal c3539M c3539S 1) c3539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3539tl c3539tr (by decide +kernel) c3539tl_closed c3539tr_closed
noncomputable def c3539 : VerifiedNonhalting4 := ⟨c3539M,
  GhostNGram.check_neverHalts c3539M c3539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3539t_closed)⟩
noncomputable def c3540M : Machine 4 := unpackMachine4 16676789397
noncomputable def c3540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3308c3e0ff80f100c3c303330cfd
noncomputable def c3540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3540t⟩
theorem c3540t_closed : every (GhostNGram.checkLocal c3540M c3540S 1) c3540t.values = true := by
  decide +kernel
noncomputable def c3540 : VerifiedNonhalting4 := ⟨c3540M,
  GhostNGram.check_neverHalts c3540M c3540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3540t_closed)⟩
noncomputable def c3541M : Machine 4 := unpackMachine4 16678389397
noncomputable def c3541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f8cfef3cbc3233c8c3e33f7ccc03c7c0c00c3c303333cfd
noncomputable def c3541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfffcfccff0fffc3f0cffffe0ff8ffe30fcf3f
noncomputable def c3541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c3541tl c3541tr
noncomputable def c3541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3541t⟩
theorem c3541tl_closed : every (GhostNGram.checkLocal c3541M c3541S 1) c3541tl.values = true := by
  decide +kernel
theorem c3541tr_closed : every (GhostNGram.checkLocal c3541M c3541S 1) c3541tr.values = true := by
  decide +kernel
theorem c3541t_closed : every (GhostNGram.checkLocal c3541M c3541S 1) c3541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c3541tl c3541tr (by decide +kernel) c3541tl_closed c3541tr_closed
noncomputable def c3541 : VerifiedNonhalting4 := ⟨c3541M,
  GhostNGram.check_neverHalts c3541M c3541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3541t_closed)⟩
noncomputable def c3542M : Machine 4 := unpackMachine4 18019349397
noncomputable def c3542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f40f133c7cf1c030ccc00c3030f0c3ccc
noncomputable def c3542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfccc3f30c33ffff8c03f0f83fe3ffbc03
noncomputable def c3542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3542tl c3542tr
noncomputable def c3542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3542t⟩
theorem c3542tl_closed : every (GhostNGram.checkLocal c3542M c3542S 1) c3542tl.values = true := by
  decide +kernel
theorem c3542tr_closed : every (GhostNGram.checkLocal c3542M c3542S 1) c3542tr.values = true := by
  decide +kernel
theorem c3542t_closed : every (GhostNGram.checkLocal c3542M c3542S 1) c3542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3542tl c3542tr (by decide +kernel) c3542tl_closed c3542tr_closed
noncomputable def c3542 : VerifiedNonhalting4 := ⟨c3542M,
  GhostNGram.check_neverHalts c3542M c3542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3542t_closed)⟩
noncomputable def c3543M : Machine 4 := unpackMachine4 18211349397
noncomputable def c3543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccff03f0cfcc03000f003330c3fe33f4c3e03c4030f0c0cccc3c73fe
noncomputable def c3543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3543t⟩
theorem c3543t_closed : every (GhostNGram.checkLocal c3543M c3543S 1) c3543t.values = true := by
  decide +kernel
noncomputable def c3543 : VerifiedNonhalting4 := ⟨c3543M,
  GhostNGram.check_neverHalts c3543M c3543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3543t_closed)⟩
noncomputable def c3544M : Machine 4 := unpackMachine4 18339349397
noncomputable def c3544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10c30ccc3f33cf000c3c30fcc3ff0
noncomputable def c3544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccc33f0c3fe3ff4c3e3cf8003
noncomputable def c3544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3544tl c3544tr
noncomputable def c3544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3544t⟩
theorem c3544tl_closed : every (GhostNGram.checkLocal c3544M c3544S 1) c3544tl.values = true := by
  decide +kernel
theorem c3544tr_closed : every (GhostNGram.checkLocal c3544M c3544S 1) c3544tr.values = true := by
  decide +kernel
theorem c3544t_closed : every (GhostNGram.checkLocal c3544M c3544S 1) c3544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3544tl c3544tr (by decide +kernel) c3544tl_closed c3544tr_closed
noncomputable def c3544 : VerifiedNonhalting4 := ⟨c3544M,
  GhostNGram.check_neverHalts c3544M c3544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3544t_closed)⟩
noncomputable def c3545M : Machine 4 := unpackMachine4 18531349397
noncomputable def c3545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f30f83fe330c0f100c3c303330cfd
noncomputable def c3545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3545t⟩
theorem c3545t_closed : every (GhostNGram.checkLocal c3545M c3545S 1) c3545t.values = true := by
  decide +kernel
noncomputable def c3545 : VerifiedNonhalting4 := ⟨c3545M,
  GhostNGram.check_neverHalts c3545M c3545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3545t_closed)⟩
noncomputable def c3546M : Machine 4 := unpackMachine4 18659349397
noncomputable def c3546tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff8cfdf3f4c3e3333ccc00c3c30f0300f1
noncomputable def c3546tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffcf3fffbc3333ccc3f
noncomputable def c3546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3546tl c3546tr
noncomputable def c3546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3546t⟩
theorem c3546tl_closed : every (GhostNGram.checkLocal c3546M c3546S 1) c3546tl.values = true := by
  decide +kernel
theorem c3546tr_closed : every (GhostNGram.checkLocal c3546M c3546S 1) c3546tr.values = true := by
  decide +kernel
theorem c3546t_closed : every (GhostNGram.checkLocal c3546M c3546S 1) c3546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3546tl c3546tr (by decide +kernel) c3546tl_closed c3546tr_closed
noncomputable def c3546 : VerifiedNonhalting4 := ⟨c3546M,
  GhostNGram.check_neverHalts c3546M c3546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3546t_closed)⟩
noncomputable def c3547M : Machine 4 := unpackMachine4 18787349397
noncomputable def c3547tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8cfdf3f7ccc00c3c3033300f1
noncomputable def c3547tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccf30ff8ffefffbcf3
noncomputable def c3547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3547tl c3547tr
noncomputable def c3547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3547t⟩
theorem c3547tl_closed : every (GhostNGram.checkLocal c3547M c3547S 1) c3547tl.values = true := by
  decide +kernel
theorem c3547tr_closed : every (GhostNGram.checkLocal c3547M c3547S 1) c3547tr.values = true := by
  decide +kernel
theorem c3547t_closed : every (GhostNGram.checkLocal c3547M c3547S 1) c3547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3547tl c3547tr (by decide +kernel) c3547tl_closed c3547tr_closed
noncomputable def c3547 : VerifiedNonhalting4 := ⟨c3547M,
  GhostNGram.check_neverHalts c3547M c3547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3547t_closed)⟩
noncomputable def c3548M : Machine 4 := unpackMachine4 18851349397
noncomputable def c3548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe33f7cfd30fbccc00c3c3033300f1
noncomputable def c3548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffcf3fffbc3333cfc3f
noncomputable def c3548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3548tl c3548tr
noncomputable def c3548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3548t⟩
theorem c3548tl_closed : every (GhostNGram.checkLocal c3548M c3548S 1) c3548tl.values = true := by
  decide +kernel
theorem c3548tr_closed : every (GhostNGram.checkLocal c3548M c3548S 1) c3548tr.values = true := by
  decide +kernel
theorem c3548t_closed : every (GhostNGram.checkLocal c3548M c3548S 1) c3548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3548tl c3548tr (by decide +kernel) c3548tl_closed c3548tr_closed
noncomputable def c3548 : VerifiedNonhalting4 := ⟨c3548M,
  GhostNGram.check_neverHalts c3548M c3548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3548t_closed)⟩
noncomputable def c3549M : Machine 4 := unpackMachine4 18979349397
noncomputable def c3549tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f40f10fc4fccf3303ccff33f0cffc3c0c03c0030f0c3f30f3c0ccc
noncomputable def c3549tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f30fc33f3fcccf3f3cfff30cccffef0cccfe30f8f3e0ffbf33
noncomputable def c3549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3549tl c3549tr
noncomputable def c3549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3549t⟩
theorem c3549tl_closed : every (GhostNGram.checkLocal c3549M c3549S 1) c3549tl.values = true := by
  decide +kernel
theorem c3549tr_closed : every (GhostNGram.checkLocal c3549M c3549S 1) c3549tr.values = true := by
  decide +kernel
theorem c3549t_closed : every (GhostNGram.checkLocal c3549M c3549S 1) c3549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3549tl c3549tr (by decide +kernel) c3549tl_closed c3549tr_closed
noncomputable def c3549 : VerifiedNonhalting4 := ⟨c3549M,
  GhostNGram.check_neverHalts c3549M c3549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3549t_closed)⟩
noncomputable def c3550M : Machine 4 := unpackMachine4 19107349397
noncomputable def c3550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f30f83fe33cc0f100c3c303330cfd
noncomputable def c3550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3550t⟩
theorem c3550t_closed : every (GhostNGram.checkLocal c3550M c3550S 1) c3550t.values = true := by
  decide +kernel
noncomputable def c3550 : VerifiedNonhalting4 := ⟨c3550M,
  GhostNGram.check_neverHalts c3550M c3550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3550t_closed)⟩
noncomputable def c3551M : Machine 4 := unpackMachine4 19171349397
noncomputable def c3551tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffefffbcfd30f83fef3300f100c3c303330cfd
noncomputable def c3551tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0cfcf3f33cfcf3f0fff3f
noncomputable def c3551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3551tl c3551tr
noncomputable def c3551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3551t⟩
theorem c3551tl_closed : every (GhostNGram.checkLocal c3551M c3551S 1) c3551tl.values = true := by
  decide +kernel
theorem c3551tr_closed : every (GhostNGram.checkLocal c3551M c3551S 1) c3551tr.values = true := by
  decide +kernel
theorem c3551t_closed : every (GhostNGram.checkLocal c3551M c3551S 1) c3551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3551tl c3551tr (by decide +kernel) c3551tl_closed c3551tr_closed
noncomputable def c3551 : VerifiedNonhalting4 := ⟨c3551M,
  GhostNGram.check_neverHalts c3551M c3551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3551t_closed)⟩
noncomputable def c3552M : Machine 4 := unpackMachine4 20579349397
noncomputable def c3552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccc3f300ccf033f0c3333cf00fc3f3000c3c3003c3ff0
noncomputable def c3552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f3cfc3030ff8ffe30fcc3e3cf8cfd03c43f13ff4cfe
noncomputable def c3552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c3552tl c3552tr
noncomputable def c3552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3552t⟩
theorem c3552tl_closed : every (GhostNGram.checkLocal c3552M c3552S 1) c3552tl.values = true := by
  decide +kernel
theorem c3552tr_closed : every (GhostNGram.checkLocal c3552M c3552S 1) c3552tr.values = true := by
  decide +kernel
theorem c3552t_closed : every (GhostNGram.checkLocal c3552M c3552S 1) c3552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c3552tl c3552tr (by decide +kernel) c3552tl_closed c3552tr_closed
noncomputable def c3552 : VerifiedNonhalting4 := ⟨c3552M,
  GhostNGram.check_neverHalts c3552M c3552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3552t_closed)⟩
noncomputable def c3553M : Machine 4 := unpackMachine4 20643349397
noncomputable def c3553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfccff30cccfc300ccf333cf0ffc3f3000c3c3003c3c0c
noncomputable def c3553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3f3ff830330fcf3e33f8ffd0fc4cfd30f83fe
noncomputable def c3553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3553tl c3553tr
noncomputable def c3553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3553t⟩
theorem c3553tl_closed : every (GhostNGram.checkLocal c3553M c3553S 1) c3553tl.values = true := by
  decide +kernel
theorem c3553tr_closed : every (GhostNGram.checkLocal c3553M c3553S 1) c3553tr.values = true := by
  decide +kernel
theorem c3553t_closed : every (GhostNGram.checkLocal c3553M c3553S 1) c3553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3553tl c3553tr (by decide +kernel) c3553tl_closed c3553tr_closed
noncomputable def c3553 : VerifiedNonhalting4 := ⟨c3553M,
  GhostNGram.check_neverHalts c3553M c3553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3553t_closed)⟩
noncomputable def c3554M : Machine 4 := unpackMachine4 20771349397
noncomputable def c3554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc7fcc03c7ccc0330ccc3f33c0c0fc3ff003c0030f0c3f30f3c3f0c
noncomputable def c3554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfc0ff30fc3c300fc33f0c0c3fe3ff8f3e3ff4c3e33f80c3
noncomputable def c3554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3554tl c3554tr
noncomputable def c3554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3554t⟩
theorem c3554tl_closed : every (GhostNGram.checkLocal c3554M c3554S 1) c3554tl.values = true := by
  decide +kernel
theorem c3554tr_closed : every (GhostNGram.checkLocal c3554M c3554S 1) c3554tr.values = true := by
  decide +kernel
theorem c3554t_closed : every (GhostNGram.checkLocal c3554M c3554S 1) c3554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3554tl c3554tr (by decide +kernel) c3554tl_closed c3554tr_closed
noncomputable def c3554 : VerifiedNonhalting4 := ⟨c3554M,
  GhostNGram.check_neverHalts c3554M c3554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3554t_closed)⟩
noncomputable def c3555M : Machine 4 := unpackMachine4 20899349397
noncomputable def c3555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfccff30cccfc300ccf333cf0ffc3f3000c3c3003c3c0c
noncomputable def c3555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3f3ff830330fcf3e33f8ffd0fc4cfd30f83fe
noncomputable def c3555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3555tl c3555tr
noncomputable def c3555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3555t⟩
theorem c3555tl_closed : every (GhostNGram.checkLocal c3555M c3555S 1) c3555tl.values = true := by
  decide +kernel
theorem c3555tr_closed : every (GhostNGram.checkLocal c3555M c3555S 1) c3555tr.values = true := by
  decide +kernel
theorem c3555t_closed : every (GhostNGram.checkLocal c3555M c3555S 1) c3555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3555tl c3555tr (by decide +kernel) c3555tl_closed c3555tr_closed
noncomputable def c3555 : VerifiedNonhalting4 := ⟨c3555M,
  GhostNGram.check_neverHalts c3555M c3555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3555t_closed)⟩
noncomputable def c3556M : Machine 4 := unpackMachine4 21091349397
noncomputable def c3556tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfccff30cccfc300ccf333cf0ffc3f3000c3c3003c3c0c
noncomputable def c3556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f3cfc3033ff800330fcf3e33f8ffd0fc4cfd30f83fe
noncomputable def c3556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3556tl c3556tr
noncomputable def c3556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3556t⟩
theorem c3556tl_closed : every (GhostNGram.checkLocal c3556M c3556S 1) c3556tl.values = true := by
  decide +kernel
theorem c3556tr_closed : every (GhostNGram.checkLocal c3556M c3556S 1) c3556tr.values = true := by
  decide +kernel
theorem c3556t_closed : every (GhostNGram.checkLocal c3556M c3556S 1) c3556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3556tl c3556tr (by decide +kernel) c3556tl_closed c3556tr_closed
noncomputable def c3556 : VerifiedNonhalting4 := ⟨c3556M,
  GhostNGram.check_neverHalts c3556M c3556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3556t_closed)⟩
noncomputable def c3557M : Machine 4 := unpackMachine4 21283349397
noncomputable def c3557tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccffc3c0cfc300f000c3c30fcc3cf0
noncomputable def c3557tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43f13fc40f1f330fccff30cf1
noncomputable def c3557tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c3557tll c3557tlr
noncomputable def c3557trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fbf3e33fbc3e3ff7ffd30f8f3e
noncomputable def c3557trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f3ffbffe0ccfc3f
noncomputable def c3557tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c3557trl c3557trr
noncomputable def c3557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3557tl c3557tr
noncomputable def c3557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3557t⟩
theorem c3557tll_closed : every (GhostNGram.checkLocal c3557M c3557S 1) c3557tll.values = true := by
  decide +kernel
theorem c3557tlr_closed : every (GhostNGram.checkLocal c3557M c3557S 1) c3557tlr.values = true := by
  decide +kernel
theorem c3557tl_closed : every (GhostNGram.checkLocal c3557M c3557S 1) c3557tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c3557tll c3557tlr (by decide +kernel) c3557tll_closed c3557tlr_closed
theorem c3557trl_closed : every (GhostNGram.checkLocal c3557M c3557S 1) c3557trl.values = true := by
  decide +kernel
theorem c3557trr_closed : every (GhostNGram.checkLocal c3557M c3557S 1) c3557trr.values = true := by
  decide +kernel
theorem c3557tr_closed : every (GhostNGram.checkLocal c3557M c3557S 1) c3557tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c3557trl c3557trr (by decide +kernel) c3557trl_closed c3557trr_closed
theorem c3557t_closed : every (GhostNGram.checkLocal c3557M c3557S 1) c3557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3557tl c3557tr (by decide +kernel) c3557tl_closed c3557tr_closed
noncomputable def c3557 : VerifiedNonhalting4 := ⟨c3557M,
  GhostNGram.check_neverHalts c3557M c3557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3557t_closed)⟩
noncomputable def c3558M : Machine 4 := unpackMachine4 21411349397
noncomputable def c3558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f40f10fc4fcc3333cccff33f0cffc3c0c03c0030f0c3f30f3c00cc
noncomputable def c3558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff0cfcc3ff0fcf3f33ccffe0ccccfe30f8f3e0ff8ff3
noncomputable def c3558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3558tl c3558tr
noncomputable def c3558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3558t⟩
theorem c3558tl_closed : every (GhostNGram.checkLocal c3558M c3558S 1) c3558tl.values = true := by
  decide +kernel
theorem c3558tr_closed : every (GhostNGram.checkLocal c3558M c3558S 1) c3558tr.values = true := by
  decide +kernel
theorem c3558t_closed : every (GhostNGram.checkLocal c3558M c3558S 1) c3558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3558tl c3558tr (by decide +kernel) c3558tl_closed c3558tr_closed
noncomputable def c3558 : VerifiedNonhalting4 := ⟨c3558M,
  GhostNGram.check_neverHalts c3558M c3558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3558t_closed)⟩
noncomputable def c3559M : Machine 4 := unpackMachine4 21539349397
noncomputable def c3559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfccff30cccfc300ccf333cf0ffc3f3000c3c3003c3c0c
noncomputable def c3559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3f3ff833330fcf3e33f8ffd0fc4cfd30f83fe
noncomputable def c3559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3559tl c3559tr
noncomputable def c3559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3559t⟩
theorem c3559tl_closed : every (GhostNGram.checkLocal c3559M c3559S 1) c3559tl.values = true := by
  decide +kernel
theorem c3559tr_closed : every (GhostNGram.checkLocal c3559M c3559S 1) c3559tr.values = true := by
  decide +kernel
theorem c3559t_closed : every (GhostNGram.checkLocal c3559M c3559S 1) c3559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3559tl c3559tr (by decide +kernel) c3559tl_closed c3559tr_closed
noncomputable def c3559 : VerifiedNonhalting4 := ⟨c3559M,
  GhostNGram.check_neverHalts c3559M c3559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3559t_closed)⟩
noncomputable def c3560M : Machine 4 := unpackMachine4 21603349397
noncomputable def c3560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfccff30cccfc300ccf333cf0ffc3f3000c3c3003c3c0c
noncomputable def c3560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3f3ff833330fcf3e33f8ffd0fc4cfd30f83fe
noncomputable def c3560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3560tl c3560tr
noncomputable def c3560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3560t⟩
theorem c3560tl_closed : every (GhostNGram.checkLocal c3560M c3560S 1) c3560tl.values = true := by
  decide +kernel
theorem c3560tr_closed : every (GhostNGram.checkLocal c3560M c3560S 1) c3560tr.values = true := by
  decide +kernel
theorem c3560t_closed : every (GhostNGram.checkLocal c3560M c3560S 1) c3560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3560tl c3560tr (by decide +kernel) c3560tl_closed c3560tr_closed
noncomputable def c3560 : VerifiedNonhalting4 := ⟨c3560M,
  GhostNGram.check_neverHalts c3560M c3560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3560t_closed)⟩
noncomputable def c3561M : Machine 4 := unpackMachine4 21731349397
noncomputable def c3561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff300f1f3300cc3330fccf033cf0ffc3f3000c3c3003c3f0c
noncomputable def c3561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f3cfc3f30ccc0f330fccfe0ff8c3e33f4ffd3cf8ffe
noncomputable def c3561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3561tl c3561tr
noncomputable def c3561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3561t⟩
theorem c3561tl_closed : every (GhostNGram.checkLocal c3561M c3561S 1) c3561tl.values = true := by
  decide +kernel
theorem c3561tr_closed : every (GhostNGram.checkLocal c3561M c3561S 1) c3561tr.values = true := by
  decide +kernel
theorem c3561t_closed : every (GhostNGram.checkLocal c3561M c3561S 1) c3561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3561tl c3561tr (by decide +kernel) c3561tl_closed c3561tr_closed
noncomputable def c3561 : VerifiedNonhalting4 := ⟨c3561M,
  GhostNGram.check_neverHalts c3561M c3561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3561t_closed)⟩
noncomputable def c3562M : Machine 4 := unpackMachine4 21795349397
noncomputable def c3562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff833f30f8cfd3ff4f3e3f33ff03333f3000c3c30f3c00f1
noncomputable def c3562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3562t⟩
theorem c3562t_closed : every (GhostNGram.checkLocal c3562M c3562S 1) c3562t.values = true := by
  decide +kernel
noncomputable def c3562 : VerifiedNonhalting4 := ⟨c3562M,
  GhostNGram.check_neverHalts c3562M c3562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3562t_closed)⟩
noncomputable def c3563M : Machine 4 := unpackMachine4 23076309397
noncomputable def c3563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf3e0ff80c233f4ffd30f8fccffc0cccfcc0030f0c0330f3c00f1
noncomputable def c3563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3563t⟩
theorem c3563t_closed : every (GhostNGram.checkLocal c3563M c3563S 1) c3563t.values = true := by
  decide +kernel
noncomputable def c3563 : VerifiedNonhalting4 := ⟨c3563M,
  GhostNGram.check_neverHalts c3563M c3563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3563t_closed)⟩
noncomputable def c3564M : Machine 4 := unpackMachine4 23077909397
noncomputable def c3564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f33fcc3330f0cfc33ccc30303f0ffc3f3000c3c30f3c3c0c
noncomputable def c3564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfcf3f00fc3fe3ff8c3f03f8c3e3cf8ffd0fc4cfd03c8cfe
noncomputable def c3564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3564tl c3564tr
noncomputable def c3564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3564t⟩
theorem c3564tl_closed : every (GhostNGram.checkLocal c3564M c3564S 1) c3564tl.values = true := by
  decide +kernel
theorem c3564tr_closed : every (GhostNGram.checkLocal c3564M c3564S 1) c3564tr.values = true := by
  decide +kernel
theorem c3564t_closed : every (GhostNGram.checkLocal c3564M c3564S 1) c3564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3564tl c3564tr (by decide +kernel) c3564tl_closed c3564tr_closed
noncomputable def c3564 : VerifiedNonhalting4 := ⟨c3564M,
  GhostNGram.check_neverHalts c3564M c3564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3564t_closed)⟩
noncomputable def c3565M : Machine 4 := unpackMachine4 24419349397
noncomputable def c3565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcccffc000c0c33f3000c3c300cc3cf0
noncomputable def c3565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0ff8003030cc3e03c4cfd3ff4f3e
noncomputable def c3565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c3565tl c3565tr
noncomputable def c3565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3565t⟩
theorem c3565tl_closed : every (GhostNGram.checkLocal c3565M c3565S 1) c3565tl.values = true := by
  decide +kernel
theorem c3565tr_closed : every (GhostNGram.checkLocal c3565M c3565S 1) c3565tr.values = true := by
  decide +kernel
theorem c3565t_closed : every (GhostNGram.checkLocal c3565M c3565S 1) c3565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c3565tl c3565tr (by decide +kernel) c3565tl_closed c3565tr_closed
noncomputable def c3565 : VerifiedNonhalting4 := ⟨c3565M,
  GhostNGram.check_neverHalts c3565M c3565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3565t_closed)⟩
noncomputable def c3566M : Machine 4 := unpackMachine4 24611349397
noncomputable def c3566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc0c300fcf3e3ff4c3e0ff80f13330fccf3c0030f0c3f30ffc0cfd
noncomputable def c3566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3566t⟩
theorem c3566t_closed : every (GhostNGram.checkLocal c3566M c3566S 1) c3566t.values = true := by
  decide +kernel
noncomputable def c3566 : VerifiedNonhalting4 := ⟨c3566M,
  GhostNGram.check_neverHalts c3566M c3566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3566t_closed)⟩
noncomputable def c3567M : Machine 4 := unpackMachine4 24739349397
noncomputable def c3567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc3fe030cc3e33f4ffd3cf8fccffc0cccfcc0030f0c0330f3c00f1
noncomputable def c3567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3567t⟩
theorem c3567t_closed : every (GhostNGram.checkLocal c3567M c3567S 1) c3567t.values = true := by
  decide +kernel
noncomputable def c3567 : VerifiedNonhalting4 := ⟨c3567M,
  GhostNGram.check_neverHalts c3567M c3567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3567t_closed)⟩
noncomputable def c3568M : Machine 4 := unpackMachine4 24931349397
noncomputable def c3568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ccc3f33cf000c3c30fcc3ff0
noncomputable def c3568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc303030c3fe3ff4c3e3cf8003
noncomputable def c3568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3568tl c3568tr
noncomputable def c3568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3568t⟩
theorem c3568tl_closed : every (GhostNGram.checkLocal c3568M c3568S 1) c3568tl.values = true := by
  decide +kernel
theorem c3568tr_closed : every (GhostNGram.checkLocal c3568M c3568S 1) c3568tr.values = true := by
  decide +kernel
theorem c3568t_closed : every (GhostNGram.checkLocal c3568M c3568S 1) c3568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3568tl c3568tr (by decide +kernel) c3568tl_closed c3568tr_closed
noncomputable def c3568 : VerifiedNonhalting4 := ⟨c3568M,
  GhostNGram.check_neverHalts c3568M c3568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3568t_closed)⟩
noncomputable def c3569M : Machine 4 := unpackMachine4 25059349397
noncomputable def c3569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3333cf000c3c30fcc3ff0
noncomputable def c3569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0f300fcf3e33f4ffd30f83fe
noncomputable def c3569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3569tl c3569tr
noncomputable def c3569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3569t⟩
theorem c3569tl_closed : every (GhostNGram.checkLocal c3569M c3569S 1) c3569tl.values = true := by
  decide +kernel
theorem c3569tr_closed : every (GhostNGram.checkLocal c3569M c3569S 1) c3569tr.values = true := by
  decide +kernel
theorem c3569t_closed : every (GhostNGram.checkLocal c3569M c3569S 1) c3569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3569tl c3569tr (by decide +kernel) c3569tl_closed c3569tr_closed
noncomputable def c3569 : VerifiedNonhalting4 := ⟨c3569M,
  GhostNGram.check_neverHalts c3569M c3569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3569t_closed)⟩
noncomputable def c3570M : Machine 4 := unpackMachine4 25123349397
noncomputable def c3570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f0c3330fccf3c3ff000c3c30fcc0c0c
noncomputable def c3570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc3fe03cc03f30f8f3e3cf4cfd3ff40fe
noncomputable def c3570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c3570tl c3570tr
noncomputable def c3570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3570t⟩
theorem c3570tl_closed : every (GhostNGram.checkLocal c3570M c3570S 1) c3570tl.values = true := by
  decide +kernel
theorem c3570tr_closed : every (GhostNGram.checkLocal c3570M c3570S 1) c3570tr.values = true := by
  decide +kernel
theorem c3570t_closed : every (GhostNGram.checkLocal c3570M c3570S 1) c3570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c3570tl c3570tr (by decide +kernel) c3570tl_closed c3570tr_closed
noncomputable def c3570 : VerifiedNonhalting4 := ⟨c3570M,
  GhostNGram.check_neverHalts c3570M c3570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3570t_closed)⟩
noncomputable def c3571M : Machine 4 := unpackMachine4 25187349397
noncomputable def c3571t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f0ff80f330f8cfd3ff4f3e3f33ff03333f3000c3c30f3c00f1
noncomputable def c3571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3571t⟩
theorem c3571t_closed : every (GhostNGram.checkLocal c3571M c3571S 1) c3571t.values = true := by
  decide +kernel
noncomputable def c3571 : VerifiedNonhalting4 := ⟨c3571M,
  GhostNGram.check_neverHalts c3571M c3571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3571t_closed)⟩
noncomputable def c3572M : Machine 4 := unpackMachine4 25251349397
noncomputable def c3572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffd30f8fcc03c4cfdf3c3ff000c3c30fcc0ccc
noncomputable def c3572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3ff30fc33f0ff80f30fccf3f
noncomputable def c3572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c3572tl c3572tr
noncomputable def c3572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3572t⟩
theorem c3572tl_closed : every (GhostNGram.checkLocal c3572M c3572S 1) c3572tl.values = true := by
  decide +kernel
theorem c3572tr_closed : every (GhostNGram.checkLocal c3572M c3572S 1) c3572tr.values = true := by
  decide +kernel
theorem c3572t_closed : every (GhostNGram.checkLocal c3572M c3572S 1) c3572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c3572tl c3572tr (by decide +kernel) c3572tl_closed c3572tr_closed
noncomputable def c3572 : VerifiedNonhalting4 := ⟨c3572M,
  GhostNGram.check_neverHalts c3572M c3572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3572t_closed)⟩
noncomputable def c3573M : Machine 4 := unpackMachine4 25379349397
noncomputable def c3573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcc03c7cccfc30ccc3f303f0ffc3f3000c3c30f3c3c0c
noncomputable def c3573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3f03fcc3f03cc3f30cfccfe0ff8c3e33f4ffd3cf8ffe
noncomputable def c3573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3573tl c3573tr
noncomputable def c3573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3573t⟩
theorem c3573tl_closed : every (GhostNGram.checkLocal c3573M c3573S 1) c3573tl.values = true := by
  decide +kernel
theorem c3573tr_closed : every (GhostNGram.checkLocal c3573M c3573S 1) c3573tr.values = true := by
  decide +kernel
theorem c3573t_closed : every (GhostNGram.checkLocal c3573M c3573S 1) c3573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3573tl c3573tr (by decide +kernel) c3573tl_closed c3573tr_closed
noncomputable def c3573 : VerifiedNonhalting4 := ⟨c3573M,
  GhostNGram.check_neverHalts c3573M c3573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3573t_closed)⟩
noncomputable def c3574M : Machine 4 := unpackMachine4 25443349397
noncomputable def c3574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10fc4fcc3333cccff33ff0f033f3000c3c30f3c3f0c
noncomputable def c3574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfc0ff0fccc3f0cfc3fe3ff8f3e3ff4c3e33f80f3
noncomputable def c3574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3574tl c3574tr
noncomputable def c3574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3574t⟩
theorem c3574tl_closed : every (GhostNGram.checkLocal c3574M c3574S 1) c3574tl.values = true := by
  decide +kernel
theorem c3574tr_closed : every (GhostNGram.checkLocal c3574M c3574S 1) c3574tr.values = true := by
  decide +kernel
theorem c3574t_closed : every (GhostNGram.checkLocal c3574M c3574S 1) c3574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3574tl c3574tr (by decide +kernel) c3574tl_closed c3574tr_closed
noncomputable def c3574 : VerifiedNonhalting4 := ⟨c3574M,
  GhostNGram.check_neverHalts c3574M c3574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3574t_closed)⟩
noncomputable def c3575M : Machine 4 := unpackMachine4 25571349397
noncomputable def c3575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc0f30fccf3e3ff4c3e0ff80f13330fccf3c0030f0c3f30ffc0cfd
noncomputable def c3575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3575t⟩
theorem c3575t_closed : every (GhostNGram.checkLocal c3575M c3575S 1) c3575t.values = true := by
  decide +kernel
noncomputable def c3575 : VerifiedNonhalting4 := ⟨c3575M,
  GhostNGram.check_neverHalts c3575M c3575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3575t_closed)⟩
noncomputable def c3576M : Machine 4 := unpackMachine4 35349437
noncomputable def c3576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffbffef3f4c3e0ffbcfc03c7c3c00c3c3033f0cfd
noncomputable def c3576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3576t⟩
theorem c3576t_closed : every (GhostNGram.checkLocal c3576M c3576S 1) c3576t.values = true := by
  decide +kernel
noncomputable def c3576 : VerifiedNonhalting4 := ⟨c3576M,
  GhostNGram.check_neverHalts c3576M c3576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3576t_closed)⟩
noncomputable def c3577M : Machine 4 := unpackMachine4 99989457
noncomputable def c3577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f1c3c7c3d33f3cfc00c3c30f0f3c31
noncomputable def c3577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003cff8ffefffbcfef008c3e33f83fe
noncomputable def c3577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3577tl c3577tr
noncomputable def c3577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3577t⟩
theorem c3577tl_closed : every (GhostNGram.checkLocal c3577M c3577S 1) c3577tl.values = true := by
  decide +kernel
theorem c3577tr_closed : every (GhostNGram.checkLocal c3577M c3577S 1) c3577tr.values = true := by
  decide +kernel
theorem c3577t_closed : every (GhostNGram.checkLocal c3577M c3577S 1) c3577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3577tl c3577tr (by decide +kernel) c3577tl_closed c3577tr_closed
noncomputable def c3577 : VerifiedNonhalting4 := ⟨c3577M,
  GhostNGram.check_neverHalts c3577M c3577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3577t_closed)⟩
noncomputable def c3578M : Machine 4 := unpackMachine4 163989457
noncomputable def c3578tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d33f7c3103c70f133f3cfc00c3c30f0f0031
noncomputable def c3578tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00f3fe3ffbffe33fbcfe300bc0230f83fe
noncomputable def c3578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3578tl c3578tr
noncomputable def c3578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3578t⟩
theorem c3578tl_closed : every (GhostNGram.checkLocal c3578M c3578S 1) c3578tl.values = true := by
  decide +kernel
theorem c3578tr_closed : every (GhostNGram.checkLocal c3578M c3578S 1) c3578tr.values = true := by
  decide +kernel
theorem c3578t_closed : every (GhostNGram.checkLocal c3578M c3578S 1) c3578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3578tl c3578tr (by decide +kernel) c3578tl_closed c3578tr_closed
noncomputable def c3578 : VerifiedNonhalting4 := ⟨c3578M,
  GhostNGram.check_neverHalts c3578M c3578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3578t_closed)⟩
noncomputable def c3579M : Machine 4 := unpackMachine4 227989457
noncomputable def c3579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f40f1c3c7c3d33f3cfc00c3c30f0f3c31
noncomputable def c3579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00cffefff8003f3f83fef008c3e33fb3fe
noncomputable def c3579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c3579tl c3579tr
noncomputable def c3579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3579t⟩
theorem c3579tl_closed : every (GhostNGram.checkLocal c3579M c3579S 1) c3579tl.values = true := by
  decide +kernel
theorem c3579tr_closed : every (GhostNGram.checkLocal c3579M c3579S 1) c3579tr.values = true := by
  decide +kernel
theorem c3579t_closed : every (GhostNGram.checkLocal c3579M c3579S 1) c3579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c3579tl c3579tr (by decide +kernel) c3579tl_closed c3579tr_closed
noncomputable def c3579 : VerifiedNonhalting4 := ⟨c3579M,
  GhostNGram.check_neverHalts c3579M c3579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3579t_closed)⟩
noncomputable def c3580M : Machine 4 := unpackMachine4 291989457
noncomputable def c3580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f1c3c7c3d33f3cfc00c3c30f0f3c31
noncomputable def c3580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00cffefff8003f3f83fef008c3e33fb3fe
noncomputable def c3580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3580tl c3580tr
noncomputable def c3580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3580t⟩
theorem c3580tl_closed : every (GhostNGram.checkLocal c3580M c3580S 1) c3580tl.values = true := by
  decide +kernel
theorem c3580tr_closed : every (GhostNGram.checkLocal c3580M c3580S 1) c3580tr.values = true := by
  decide +kernel
theorem c3580t_closed : every (GhostNGram.checkLocal c3580M c3580S 1) c3580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3580tl c3580tr (by decide +kernel) c3580tl_closed c3580tr_closed
noncomputable def c3580 : VerifiedNonhalting4 := ⟨c3580M,
  GhostNGram.check_neverHalts c3580M c3580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3580t_closed)⟩
noncomputable def c3581M : Machine 4 := unpackMachine4 419989457
noncomputable def c3581tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0f7f03dfc3f3f031003c7f03c0c3f3f030000c0f0303c0f0f0fc
noncomputable def c3581tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcffbc00300ff833fe3cff830fe3c3fbf0023c3f7f0fd0c0fbf0fe
noncomputable def c3581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c3581tl c3581tr
noncomputable def c3581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c3581t⟩
theorem c3581tl_closed : every (GhostNGram.checkLocal c3581M c3581S 2) c3581tl.values = true := by
  decide +kernel
theorem c3581tr_closed : every (GhostNGram.checkLocal c3581M c3581S 2) c3581tr.values = true := by
  decide +kernel
theorem c3581t_closed : every (GhostNGram.checkLocal c3581M c3581S 2) c3581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c3581tl c3581tr (by decide +kernel) c3581tl_closed c3581tr_closed
noncomputable def c3581 : VerifiedNonhalting4 := ⟨c3581M,
  GhostNGram.check_neverHalts c3581M c3581S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3581t_closed)⟩
noncomputable def c3582M : Machine 4 := unpackMachine4 483989457
noncomputable def c3582tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d30c7c3103c4cfc00c3c30f0f3cfc
noncomputable def c3582tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30030ff8ffefff8cfef3f7c0230fbcfe
noncomputable def c3582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3582tl c3582tr
noncomputable def c3582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3582t⟩
theorem c3582tl_closed : every (GhostNGram.checkLocal c3582M c3582S 1) c3582tl.values = true := by
  decide +kernel
theorem c3582tr_closed : every (GhostNGram.checkLocal c3582M c3582S 1) c3582tr.values = true := by
  decide +kernel
theorem c3582t_closed : every (GhostNGram.checkLocal c3582M c3582S 1) c3582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3582tl c3582tr (by decide +kernel) c3582tl_closed c3582tr_closed
noncomputable def c3582 : VerifiedNonhalting4 := ⟨c3582M,
  GhostNGram.check_neverHalts c3582M c3582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3582t_closed)⟩
noncomputable def c3583M : Machine 4 := unpackMachine4 547989457
noncomputable def c3583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4cfc00c3c30f0f3cfc
noncomputable def c3583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30030ff8ffefff8cfe300bc0230fbcfe
noncomputable def c3583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3583tl c3583tr
noncomputable def c3583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3583t⟩
theorem c3583tl_closed : every (GhostNGram.checkLocal c3583M c3583S 1) c3583tl.values = true := by
  decide +kernel
theorem c3583tr_closed : every (GhostNGram.checkLocal c3583M c3583S 1) c3583tr.values = true := by
  decide +kernel
theorem c3583t_closed : every (GhostNGram.checkLocal c3583M c3583S 1) c3583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3583tl c3583tr (by decide +kernel) c3583tl_closed c3583tr_closed
noncomputable def c3583 : VerifiedNonhalting4 := ⟨c3583M,
  GhostNGram.check_neverHalts c3583M c3583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3583t_closed)⟩
noncomputable def c3584M : Machine 4 := unpackMachine4 803989457
noncomputable def c3584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7c3103c70f133f3cfc00c3c30f0f0c31
noncomputable def c3584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cf3fe3ffbffe33fbcfef3f7c0230f83fe
noncomputable def c3584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3584tl c3584tr
noncomputable def c3584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3584t⟩
theorem c3584tl_closed : every (GhostNGram.checkLocal c3584M c3584S 1) c3584tl.values = true := by
  decide +kernel
theorem c3584tr_closed : every (GhostNGram.checkLocal c3584M c3584S 1) c3584tr.values = true := by
  decide +kernel
theorem c3584t_closed : every (GhostNGram.checkLocal c3584M c3584S 1) c3584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3584tl c3584tr (by decide +kernel) c3584tl_closed c3584tr_closed
noncomputable def c3584 : VerifiedNonhalting4 := ⟨c3584M,
  GhostNGram.check_neverHalts c3584M c3584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3584t_closed)⟩
noncomputable def c3585M : Machine 4 := unpackMachine4 867989457
noncomputable def c3585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f1c3c7c3d33f3cfc00c3c30f0f3c31
noncomputable def c3585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cf3fe3ffbffe33fbcfe300bc0230f83fe
noncomputable def c3585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3585tl c3585tr
noncomputable def c3585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3585t⟩
theorem c3585tl_closed : every (GhostNGram.checkLocal c3585M c3585S 1) c3585tl.values = true := by
  decide +kernel
theorem c3585tr_closed : every (GhostNGram.checkLocal c3585M c3585S 1) c3585tr.values = true := by
  decide +kernel
theorem c3585t_closed : every (GhostNGram.checkLocal c3585M c3585S 1) c3585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3585tl c3585tr (by decide +kernel) c3585tl_closed c3585tr_closed
noncomputable def c3585 : VerifiedNonhalting4 := ⟨c3585M,
  GhostNGram.check_neverHalts c3585M c3585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3585t_closed)⟩
noncomputable def c3586M : Machine 4 := unpackMachine4 931989457
noncomputable def c3586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f40f1c3c7c3d33f3cfc00c3c30f0f3c31
noncomputable def c3586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfffec0ccc330ffb3fe30f8cfef3f8ffe
noncomputable def c3586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c3586tl c3586tr
noncomputable def c3586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3586t⟩
theorem c3586tl_closed : every (GhostNGram.checkLocal c3586M c3586S 1) c3586tl.values = true := by
  decide +kernel
theorem c3586tr_closed : every (GhostNGram.checkLocal c3586M c3586S 1) c3586tr.values = true := by
  decide +kernel
theorem c3586t_closed : every (GhostNGram.checkLocal c3586M c3586S 1) c3586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c3586tl c3586tr (by decide +kernel) c3586tl_closed c3586tr_closed
noncomputable def c3586 : VerifiedNonhalting4 := ⟨c3586M,
  GhostNGram.check_neverHalts c3586M c3586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3586t_closed)⟩
noncomputable def c3587M : Machine 4 := unpackMachine4 1059989457
noncomputable def c3587tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fcfc0f030fc3c3f3f0f0000c0f0303c3c0f03c
noncomputable def c3587tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3f7f03d0c3f400f13cff3f3fcfc0c4f03d
noncomputable def c3587tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13308) c3587tll c3587tlr
noncomputable def c3587trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3f830fe3c3fbf0020cff4f3fdfcff4303e
noncomputable def c3587trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00ccfffeffff80ffe0cff8f3fefcff83ffe
noncomputable def c3587tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c3587trl c3587trr
noncomputable def c3587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c3587tl c3587tr
noncomputable def c3587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3587t⟩
theorem c3587tll_closed : every (GhostNGram.checkLocal c3587M c3587S 2) c3587tll.values = true := by
  decide +kernel
theorem c3587tlr_closed : every (GhostNGram.checkLocal c3587M c3587S 2) c3587tlr.values = true := by
  decide +kernel
theorem c3587tl_closed : every (GhostNGram.checkLocal c3587M c3587S 2) c3587tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13308) c3587tll c3587tlr (by decide +kernel) c3587tll_closed c3587tlr_closed
theorem c3587trl_closed : every (GhostNGram.checkLocal c3587M c3587S 2) c3587trl.values = true := by
  decide +kernel
theorem c3587trr_closed : every (GhostNGram.checkLocal c3587M c3587S 2) c3587trr.values = true := by
  decide +kernel
theorem c3587tr_closed : every (GhostNGram.checkLocal c3587M c3587S 2) c3587tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c3587trl c3587trr (by decide +kernel) c3587trl_closed c3587trr_closed
theorem c3587t_closed : every (GhostNGram.checkLocal c3587M c3587S 2) c3587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c3587tl c3587tr (by decide +kernel) c3587tl_closed c3587tr_closed
noncomputable def c3587 : VerifiedNonhalting4 := ⟨c3587M,
  GhostNGram.check_neverHalts c3587M c3587S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3587t_closed)⟩
noncomputable def c3588M : Machine 4 := unpackMachine4 1123989457
noncomputable def c3588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f40f133c7cf133f3cfc00c3c30f0f3c31
noncomputable def c3588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc3fe3ffbffef0f8cfef3f7c0230fbcfe
noncomputable def c3588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3588tl c3588tr
noncomputable def c3588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3588t⟩
theorem c3588tl_closed : every (GhostNGram.checkLocal c3588M c3588S 1) c3588tl.values = true := by
  decide +kernel
theorem c3588tr_closed : every (GhostNGram.checkLocal c3588M c3588S 1) c3588tr.values = true := by
  decide +kernel
theorem c3588t_closed : every (GhostNGram.checkLocal c3588M c3588S 1) c3588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3588tl c3588tr (by decide +kernel) c3588tl_closed c3588tr_closed
noncomputable def c3588 : VerifiedNonhalting4 := ⟨c3588M,
  GhostNGram.check_neverHalts c3588M c3588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3588t_closed)⟩
noncomputable def c3589M : Machine 4 := unpackMachine4 1316789457
noncomputable def c3589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf1f0f7c3103c4cf1f0f0cfc00c3030f0c3cfc
noncomputable def c3589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c3fe3ffbffef0f8cfef3f7c0230fbcfe
noncomputable def c3589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3589tl c3589tr
noncomputable def c3589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3589t⟩
theorem c3589tl_closed : every (GhostNGram.checkLocal c3589M c3589S 1) c3589tl.values = true := by
  decide +kernel
theorem c3589tr_closed : every (GhostNGram.checkLocal c3589M c3589S 1) c3589tr.values = true := by
  decide +kernel
theorem c3589t_closed : every (GhostNGram.checkLocal c3589M c3589S 1) c3589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3589tl c3589tr (by decide +kernel) c3589tl_closed c3589tr_closed
noncomputable def c3589 : VerifiedNonhalting4 := ⟨c3589M,
  GhostNGram.check_neverHalts c3589M c3589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3589t_closed)⟩
noncomputable def c3590M : Machine 4 := unpackMachine4 2596789457
noncomputable def c3590tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f70f1f0c40f1f0f7cfc00c7c3c00c3c3033f3031
noncomputable def c3590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ffff800fc03c3fecff8cfef008c3ef3f8ffe
noncomputable def c3590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c3590tl c3590tr
noncomputable def c3590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3590t⟩
theorem c3590tl_closed : every (GhostNGram.checkLocal c3590M c3590S 1) c3590tl.values = true := by
  decide +kernel
theorem c3590tr_closed : every (GhostNGram.checkLocal c3590M c3590S 1) c3590tr.values = true := by
  decide +kernel
theorem c3590t_closed : every (GhostNGram.checkLocal c3590M c3590S 1) c3590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c3590tl c3590tr (by decide +kernel) c3590tl_closed c3590tr_closed
noncomputable def c3590 : VerifiedNonhalting4 := ⟨c3590M,
  GhostNGram.check_neverHalts c3590M c3590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3590t_closed)⟩
noncomputable def c3591M : Machine 4 := unpackMachine4 7716789457
noncomputable def c3591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1f0f7cfc30c7c3130f3c3c00c3c3000f0cfc
noncomputable def c3591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cffefff8c0f33fbcfef3f7c0230f83fe
noncomputable def c3591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3591tl c3591tr
noncomputable def c3591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3591t⟩
theorem c3591tl_closed : every (GhostNGram.checkLocal c3591M c3591S 1) c3591tl.values = true := by
  decide +kernel
theorem c3591tr_closed : every (GhostNGram.checkLocal c3591M c3591S 1) c3591tr.values = true := by
  decide +kernel
theorem c3591t_closed : every (GhostNGram.checkLocal c3591M c3591S 1) c3591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3591tl c3591tr (by decide +kernel) c3591tl_closed c3591tr_closed
noncomputable def c3591 : VerifiedNonhalting4 := ⟨c3591M,
  GhostNGram.check_neverHalts c3591M c3591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3591t_closed)⟩
noncomputable def c3592M : Machine 4 := unpackMachine4 8996789457
noncomputable def c3592tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303d3c0f4f031fc0c400f13c0f3f03c000c0f0300c0f030fc
noncomputable def c3592tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc03ff0fe00ff8f00f003f830fe0c3f7f0020c0f8f0fe
noncomputable def c3592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c3592tl c3592tr
noncomputable def c3592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c3592t⟩
theorem c3592tl_closed : every (GhostNGram.checkLocal c3592M c3592S 2) c3592tl.values = true := by
  decide +kernel
theorem c3592tr_closed : every (GhostNGram.checkLocal c3592M c3592S 2) c3592tr.values = true := by
  decide +kernel
theorem c3592t_closed : every (GhostNGram.checkLocal c3592M c3592S 2) c3592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c3592tl c3592tr (by decide +kernel) c3592tl_closed c3592tr_closed
noncomputable def c3592 : VerifiedNonhalting4 := ⟨c3592M,
  GhostNGram.check_neverHalts c3592M c3592S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3592t_closed)⟩
noncomputable def c3593M : Machine 4 := unpackMachine4 10276789457
noncomputable def c3593tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3f4f0fd3c0f7f031003c7f03d3c3f3f03c0c3f3f030000c0f0303c0f3f0fc
noncomputable def c3593tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00ffc03cf3fe00ff833fefcff830fe3c3f8f03efc008303efc0fbf0fe
noncomputable def c3593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c3593tl c3593tr
noncomputable def c3593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c3593t⟩
theorem c3593tl_closed : every (GhostNGram.checkLocal c3593M c3593S 2) c3593tl.values = true := by
  decide +kernel
theorem c3593tr_closed : every (GhostNGram.checkLocal c3593M c3593S 2) c3593tr.values = true := by
  decide +kernel
theorem c3593t_closed : every (GhostNGram.checkLocal c3593M c3593S 2) c3593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c3593tl c3593tr (by decide +kernel) c3593tl_closed c3593tr_closed
noncomputable def c3593 : VerifiedNonhalting4 := ⟨c3593M,
  GhostNGram.check_neverHalts c3593M c3593S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3593t_closed)⟩
noncomputable def c3594M : Machine 4 := unpackMachine4 14116789457
noncomputable def c3594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4cfc00c3c30f0f3cfc
noncomputable def c3594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3ffbffe30ffcfef008c3e33f83fe
noncomputable def c3594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3594tl c3594tr
noncomputable def c3594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3594t⟩
theorem c3594tl_closed : every (GhostNGram.checkLocal c3594M c3594S 1) c3594tl.values = true := by
  decide +kernel
theorem c3594tr_closed : every (GhostNGram.checkLocal c3594M c3594S 1) c3594tr.values = true := by
  decide +kernel
theorem c3594t_closed : every (GhostNGram.checkLocal c3594M c3594S 1) c3594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3594tl c3594tr (by decide +kernel) c3594tl_closed c3594tr_closed
noncomputable def c3594 : VerifiedNonhalting4 := ⟨c3594M,
  GhostNGram.check_neverHalts c3594M c3594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3594t_closed)⟩
noncomputable def c3595M : Machine 4 := unpackMachine4 15396789457
noncomputable def c3595tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4cfc00c3c30f0f3cfc
noncomputable def c3595tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3ffbffe30ffcfef008c3e33f83fe
noncomputable def c3595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3595tl c3595tr
noncomputable def c3595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3595t⟩
theorem c3595tl_closed : every (GhostNGram.checkLocal c3595M c3595S 1) c3595tl.values = true := by
  decide +kernel
theorem c3595tr_closed : every (GhostNGram.checkLocal c3595M c3595S 1) c3595tr.values = true := by
  decide +kernel
theorem c3595t_closed : every (GhostNGram.checkLocal c3595M c3595S 1) c3595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3595tl c3595tr (by decide +kernel) c3595tl_closed c3595tr_closed
noncomputable def c3595 : VerifiedNonhalting4 := ⟨c3595M,
  GhostNGram.check_neverHalts c3595M c3595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3595t_closed)⟩
noncomputable def c3596M : Machine 4 := unpackMachine4 16676789457
noncomputable def c3596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4cfc00c3c30f0f3cfc
noncomputable def c3596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3ffbffe30ffcfef008c3e33f83fe
noncomputable def c3596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3596tl c3596tr
noncomputable def c3596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3596t⟩
theorem c3596tl_closed : every (GhostNGram.checkLocal c3596M c3596S 1) c3596tl.values = true := by
  decide +kernel
theorem c3596tr_closed : every (GhostNGram.checkLocal c3596M c3596S 1) c3596tr.values = true := by
  decide +kernel
theorem c3596t_closed : every (GhostNGram.checkLocal c3596M c3596S 1) c3596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3596tl c3596tr (by decide +kernel) c3596tl_closed c3596tr_closed
noncomputable def c3596 : VerifiedNonhalting4 := ⟨c3596M,
  GhostNGram.check_neverHalts c3596M c3596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3596t_closed)⟩
noncomputable def c3597M : Machine 4 := unpackMachine4 20516789457
noncomputable def c3597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f7cfcf0c40f1f0f00fc00c3c3030f0cfc
noncomputable def c3597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fc3fe3ffbffe03f8cfef3f7c0230fbcfe
noncomputable def c3597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3597tl c3597tr
noncomputable def c3597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3597t⟩
theorem c3597tl_closed : every (GhostNGram.checkLocal c3597M c3597S 1) c3597tl.values = true := by
  decide +kernel
theorem c3597tr_closed : every (GhostNGram.checkLocal c3597M c3597S 1) c3597tr.values = true := by
  decide +kernel
theorem c3597t_closed : every (GhostNGram.checkLocal c3597M c3597S 1) c3597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3597tl c3597tr (by decide +kernel) c3597tl_closed c3597tr_closed
noncomputable def c3597 : VerifiedNonhalting4 := ⟨c3597M,
  GhostNGram.check_neverHalts c3597M c3597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3597t_closed)⟩
noncomputable def c3598M : Machine 4 := unpackMachine4 21796789457
noncomputable def c3598tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0f430fdfc0c400f13c0f430fc3c3f0f03c000c0f030fc0f3f0fc
noncomputable def c3598tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0fff03f0cff8f3fefcff8f0fefc3f8303efc3f7f0020c3f803fe
noncomputable def c3598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c3598tl c3598tr
noncomputable def c3598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c3598t⟩
theorem c3598tl_closed : every (GhostNGram.checkLocal c3598M c3598S 2) c3598tl.values = true := by
  decide +kernel
theorem c3598tr_closed : every (GhostNGram.checkLocal c3598M c3598S 2) c3598tr.values = true := by
  decide +kernel
theorem c3598t_closed : every (GhostNGram.checkLocal c3598M c3598S 2) c3598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c3598tl c3598tr (by decide +kernel) c3598tl_closed c3598tr_closed
noncomputable def c3598 : VerifiedNonhalting4 := ⟨c3598M,
  GhostNGram.check_neverHalts c3598M c3598S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3598t_closed)⟩
noncomputable def c3599M : Machine 4 := unpackMachine4 23076789457
noncomputable def c3599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7c3103c7c3df0f0cfc00c3c3030f3cfc
noncomputable def c3599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcffefff8c3f33fbcfef008c3e03f83fe
noncomputable def c3599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3599tl c3599tr
noncomputable def c3599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3599t⟩
theorem c3599tl_closed : every (GhostNGram.checkLocal c3599M c3599S 1) c3599tl.values = true := by
  decide +kernel
theorem c3599tr_closed : every (GhostNGram.checkLocal c3599M c3599S 1) c3599tr.values = true := by
  decide +kernel
theorem c3599t_closed : every (GhostNGram.checkLocal c3599M c3599S 1) c3599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3599tl c3599tr (by decide +kernel) c3599tl_closed c3599tr_closed
noncomputable def c3599 : VerifiedNonhalting4 := ⟨c3599M,
  GhostNGram.check_neverHalts c3599M c3599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3599t_closed)⟩
noncomputable def c3600M : Machine 4 := unpackMachine4 101589457
noncomputable def c3600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf1f0f7c3103c4cf1f0f0cfc00c3030f0c3cfc
noncomputable def c3600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c3fe3ffbffef0f8cfef3f7c3230fbcfe
noncomputable def c3600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3600tl c3600tr
noncomputable def c3600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3600t⟩
theorem c3600tl_closed : every (GhostNGram.checkLocal c3600M c3600S 1) c3600tl.values = true := by
  decide +kernel
theorem c3600tr_closed : every (GhostNGram.checkLocal c3600M c3600S 1) c3600tr.values = true := by
  decide +kernel
theorem c3600t_closed : every (GhostNGram.checkLocal c3600M c3600S 1) c3600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3600tl c3600tr (by decide +kernel) c3600tl_closed c3600tr_closed
noncomputable def c3600 : VerifiedNonhalting4 := ⟨c3600M,
  GhostNGram.check_neverHalts c3600M c3600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3600t_closed)⟩
noncomputable def c3601M : Machine 4 := unpackMachine4 165589457
noncomputable def c3601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d33f7c3103c70f133f3cfc00c3c30f0f3031
noncomputable def c3601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00f3fe3ffbffe33fbcfe30cbc3230f83fe
noncomputable def c3601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3601tl c3601tr
noncomputable def c3601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3601t⟩
theorem c3601tl_closed : every (GhostNGram.checkLocal c3601M c3601S 1) c3601tl.values = true := by
  decide +kernel
theorem c3601tr_closed : every (GhostNGram.checkLocal c3601M c3601S 1) c3601tr.values = true := by
  decide +kernel
theorem c3601t_closed : every (GhostNGram.checkLocal c3601M c3601S 1) c3601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3601tl c3601tr (by decide +kernel) c3601tl_closed c3601tr_closed
noncomputable def c3601 : VerifiedNonhalting4 := ⟨c3601M,
  GhostNGram.check_neverHalts c3601M c3601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3601t_closed)⟩
noncomputable def c3602M : Machine 4 := unpackMachine4 229589457
noncomputable def c3602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f40f1c3c7c3d33f3cfc00c3c30f0f3c31
noncomputable def c3602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cffefff8c03f3f83fef0c8c3e33fb3fe
noncomputable def c3602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3602tl c3602tr
noncomputable def c3602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3602t⟩
theorem c3602tl_closed : every (GhostNGram.checkLocal c3602M c3602S 1) c3602tl.values = true := by
  decide +kernel
theorem c3602tr_closed : every (GhostNGram.checkLocal c3602M c3602S 1) c3602tr.values = true := by
  decide +kernel
theorem c3602t_closed : every (GhostNGram.checkLocal c3602M c3602S 1) c3602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3602tl c3602tr (by decide +kernel) c3602tl_closed c3602tr_closed
noncomputable def c3602 : VerifiedNonhalting4 := ⟨c3602M,
  GhostNGram.check_neverHalts c3602M c3602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3602t_closed)⟩
noncomputable def c3603M : Machine 4 := unpackMachine4 293589457
noncomputable def c3603tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f40f1c3c7c3d33f3cfc00c3c30f0f3c31
noncomputable def c3603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00fffe000f0030ffb3fe30f8cfef3f8ffe
noncomputable def c3603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3603tl c3603tr
noncomputable def c3603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3603t⟩
theorem c3603tl_closed : every (GhostNGram.checkLocal c3603M c3603S 1) c3603tl.values = true := by
  decide +kernel
theorem c3603tr_closed : every (GhostNGram.checkLocal c3603M c3603S 1) c3603tr.values = true := by
  decide +kernel
theorem c3603t_closed : every (GhostNGram.checkLocal c3603M c3603S 1) c3603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3603tl c3603tr (by decide +kernel) c3603tl_closed c3603tr_closed
noncomputable def c3603 : VerifiedNonhalting4 := ⟨c3603M,
  GhostNGram.check_neverHalts c3603M c3603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3603t_closed)⟩
noncomputable def c3604M : Machine 4 := unpackMachine4 421589457
noncomputable def c3604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df3f3c3103c7c3c00c3c3030f0cfc
noncomputable def c3604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c030ff8ffefff8cfef3f7c3230fbcfe
noncomputable def c3604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3604tl c3604tr
noncomputable def c3604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3604t⟩
theorem c3604tl_closed : every (GhostNGram.checkLocal c3604M c3604S 1) c3604tl.values = true := by
  decide +kernel
theorem c3604tr_closed : every (GhostNGram.checkLocal c3604M c3604S 1) c3604tr.values = true := by
  decide +kernel
theorem c3604t_closed : every (GhostNGram.checkLocal c3604M c3604S 1) c3604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3604tl c3604tr (by decide +kernel) c3604tl_closed c3604tr_closed
noncomputable def c3604 : VerifiedNonhalting4 := ⟨c3604M,
  GhostNGram.check_neverHalts c3604M c3604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3604t_closed)⟩
noncomputable def c3605M : Machine 4 := unpackMachine4 485589457
noncomputable def c3605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7c3103c4c3df0f0cfc00c3c3030f3cfc
noncomputable def c3605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c3fe3ffbffe03f8cfef3f7c3230fbcfe
noncomputable def c3605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3605tl c3605tr
noncomputable def c3605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3605t⟩
theorem c3605tl_closed : every (GhostNGram.checkLocal c3605M c3605S 1) c3605tl.values = true := by
  decide +kernel
theorem c3605tr_closed : every (GhostNGram.checkLocal c3605M c3605S 1) c3605tr.values = true := by
  decide +kernel
theorem c3605t_closed : every (GhostNGram.checkLocal c3605M c3605S 1) c3605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3605tl c3605tr (by decide +kernel) c3605tl_closed c3605tr_closed
noncomputable def c3605 : VerifiedNonhalting4 := ⟨c3605M,
  GhostNGram.check_neverHalts c3605M c3605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3605t_closed)⟩
noncomputable def c3606M : Machine 4 := unpackMachine4 549589457
noncomputable def c3606tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4cfc00c3c30f0f3cfc
noncomputable def c3606tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c030ff8ffefff8cfef0c8c3ef0fbcfe
noncomputable def c3606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3606tl c3606tr
noncomputable def c3606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3606t⟩
theorem c3606tl_closed : every (GhostNGram.checkLocal c3606M c3606S 1) c3606tl.values = true := by
  decide +kernel
theorem c3606tr_closed : every (GhostNGram.checkLocal c3606M c3606S 1) c3606tr.values = true := by
  decide +kernel
theorem c3606t_closed : every (GhostNGram.checkLocal c3606M c3606S 1) c3606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3606tl c3606tr (by decide +kernel) c3606tl_closed c3606tr_closed
noncomputable def c3606 : VerifiedNonhalting4 := ⟨c3606M,
  GhostNGram.check_neverHalts c3606M c3606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3606t_closed)⟩
noncomputable def c3607M : Machine 4 := unpackMachine4 741589457
noncomputable def c3607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4cfc00c3c30f0f3cfc
noncomputable def c3607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccffefffbcfef0c8c3e33f83fe
noncomputable def c3607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3607tl c3607tr
noncomputable def c3607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3607t⟩
theorem c3607tl_closed : every (GhostNGram.checkLocal c3607M c3607S 1) c3607tl.values = true := by
  decide +kernel
theorem c3607tr_closed : every (GhostNGram.checkLocal c3607M c3607S 1) c3607tr.values = true := by
  decide +kernel
theorem c3607t_closed : every (GhostNGram.checkLocal c3607M c3607S 1) c3607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3607tl c3607tr (by decide +kernel) c3607tl_closed c3607tr_closed
noncomputable def c3607 : VerifiedNonhalting4 := ⟨c3607M,
  GhostNGram.check_neverHalts c3607M c3607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3607t_closed)⟩
noncomputable def c3608M : Machine 4 := unpackMachine4 805589457
noncomputable def c3608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4cfc00c3c30f0f3cfc
noncomputable def c3608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccffefffbcfef0c8c3e33f83fe
noncomputable def c3608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3608tl c3608tr
noncomputable def c3608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3608t⟩
theorem c3608tl_closed : every (GhostNGram.checkLocal c3608M c3608S 1) c3608tl.values = true := by
  decide +kernel
theorem c3608tr_closed : every (GhostNGram.checkLocal c3608M c3608S 1) c3608tr.values = true := by
  decide +kernel
theorem c3608t_closed : every (GhostNGram.checkLocal c3608M c3608S 1) c3608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3608tl c3608tr (by decide +kernel) c3608tl_closed c3608tr_closed
noncomputable def c3608 : VerifiedNonhalting4 := ⟨c3608M,
  GhostNGram.check_neverHalts c3608M c3608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3608t_closed)⟩
noncomputable def c3609M : Machine 4 := unpackMachine4 869589457
noncomputable def c3609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4cfc00c3c30f0f3cfc
noncomputable def c3609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccffefffbcfef0c8c3e33f83fe
noncomputable def c3609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3609tl c3609tr
noncomputable def c3609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3609t⟩
theorem c3609tl_closed : every (GhostNGram.checkLocal c3609M c3609S 1) c3609tl.values = true := by
  decide +kernel
theorem c3609tr_closed : every (GhostNGram.checkLocal c3609M c3609S 1) c3609tr.values = true := by
  decide +kernel
theorem c3609t_closed : every (GhostNGram.checkLocal c3609M c3609S 1) c3609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3609tl c3609tr (by decide +kernel) c3609tl_closed c3609tr_closed
noncomputable def c3609 : VerifiedNonhalting4 := ⟨c3609M,
  GhostNGram.check_neverHalts c3609M c3609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3609t_closed)⟩
noncomputable def c3610M : Machine 4 := unpackMachine4 933589457
noncomputable def c3610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4cfc00c3c30f0f3cfc
noncomputable def c3610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccffefffbcfef0c8c3e33f83fe
noncomputable def c3610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3610tl c3610tr
noncomputable def c3610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3610t⟩
theorem c3610tl_closed : every (GhostNGram.checkLocal c3610M c3610S 1) c3610tl.values = true := by
  decide +kernel
theorem c3610tr_closed : every (GhostNGram.checkLocal c3610M c3610S 1) c3610tr.values = true := by
  decide +kernel
theorem c3610t_closed : every (GhostNGram.checkLocal c3610M c3610S 1) c3610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3610tl c3610tr (by decide +kernel) c3610tl_closed c3610tr_closed
noncomputable def c3610 : VerifiedNonhalting4 := ⟨c3610M,
  GhostNGram.check_neverHalts c3610M c3610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3610t_closed)⟩
noncomputable def c3611M : Machine 4 := unpackMachine4 1061589457
noncomputable def c3611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4cfc00c3c30f0f3cfc
noncomputable def c3611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccffefffbcfef0c8c3e33f83fe
noncomputable def c3611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3611tl c3611tr
noncomputable def c3611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3611t⟩
theorem c3611tl_closed : every (GhostNGram.checkLocal c3611M c3611S 1) c3611tl.values = true := by
  decide +kernel
theorem c3611tr_closed : every (GhostNGram.checkLocal c3611M c3611S 1) c3611tr.values = true := by
  decide +kernel
theorem c3611t_closed : every (GhostNGram.checkLocal c3611M c3611S 1) c3611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3611tl c3611tr (by decide +kernel) c3611tl_closed c3611tr_closed
noncomputable def c3611 : VerifiedNonhalting4 := ⟨c3611M,
  GhostNGram.check_neverHalts c3611M c3611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3611t_closed)⟩
noncomputable def c3612M : Machine 4 := unpackMachine4 1125589457
noncomputable def c3612tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4cfc00c3c30f0f3cfc
noncomputable def c3612tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccffefffbcfef0c8c3e33f83fe
noncomputable def c3612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3612tl c3612tr
noncomputable def c3612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3612t⟩
theorem c3612tl_closed : every (GhostNGram.checkLocal c3612M c3612S 1) c3612tl.values = true := by
  decide +kernel
theorem c3612tr_closed : every (GhostNGram.checkLocal c3612M c3612S 1) c3612tr.values = true := by
  decide +kernel
theorem c3612t_closed : every (GhostNGram.checkLocal c3612M c3612S 1) c3612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3612tl c3612tr (by decide +kernel) c3612tl_closed c3612tr_closed
noncomputable def c3612 : VerifiedNonhalting4 := ⟨c3612M,
  GhostNGram.check_neverHalts c3612M c3612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3612t_closed)⟩
noncomputable def c3613M : Machine 4 := unpackMachine4 1189589457
noncomputable def c3613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4cfc00c3c30f0f3cfc
noncomputable def c3613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccffefffbcfef0c8c3e33f83fe
noncomputable def c3613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3613tl c3613tr
noncomputable def c3613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3613t⟩
theorem c3613tl_closed : every (GhostNGram.checkLocal c3613M c3613S 1) c3613tl.values = true := by
  decide +kernel
theorem c3613tr_closed : every (GhostNGram.checkLocal c3613M c3613S 1) c3613tr.values = true := by
  decide +kernel
theorem c3613t_closed : every (GhostNGram.checkLocal c3613M c3613S 1) c3613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3613tl c3613tr (by decide +kernel) c3613tl_closed c3613tr_closed
noncomputable def c3613 : VerifiedNonhalting4 := ⟨c3613M,
  GhostNGram.check_neverHalts c3613M c3613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3613t_closed)⟩
noncomputable def c3614M : Machine 4 := unpackMachine4 1318389457
noncomputable def c3614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f1f0f4c31f0c40f1f0f0cfc00c3c30c0f3cfc
noncomputable def c3614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f3fe3ffbffe33fbcfef3f7c3230f83fe
noncomputable def c3614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3614tl c3614tr
noncomputable def c3614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3614t⟩
theorem c3614tl_closed : every (GhostNGram.checkLocal c3614M c3614S 1) c3614tl.values = true := by
  decide +kernel
theorem c3614tr_closed : every (GhostNGram.checkLocal c3614M c3614S 1) c3614tr.values = true := by
  decide +kernel
theorem c3614t_closed : every (GhostNGram.checkLocal c3614M c3614S 1) c3614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3614tl c3614tr (by decide +kernel) c3614tl_closed c3614tr_closed
noncomputable def c3614 : VerifiedNonhalting4 := ⟨c3614M,
  GhostNGram.check_neverHalts c3614M c3614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3614t_closed)⟩
noncomputable def c3615M : Machine 4 := unpackMachine4 3878389457
noncomputable def c3615tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f1cc3f3f031003c4f03c000c330303c0c030fc
noncomputable def c3615tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc833f2ccfcb30fd303f7c0fd0c3f7f032
noncomputable def c3615tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c3615tll c3615tlr
noncomputable def c3615trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cfc0ff8c3fef0ffb30fef00f8303e0c3f803fe
noncomputable def c3615trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff3f3fcf3ff3fcfcf03f3f0fcf33f3c3fcf
noncomputable def c3615tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258255) c3615trl c3615trr
noncomputable def c3615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c3615tl c3615tr
noncomputable def c3615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3615t⟩
theorem c3615tll_closed : every (GhostNGram.checkLocal c3615M c3615S 2) c3615tll.values = true := by
  decide +kernel
theorem c3615tlr_closed : every (GhostNGram.checkLocal c3615M c3615S 2) c3615tlr.values = true := by
  decide +kernel
theorem c3615tl_closed : every (GhostNGram.checkLocal c3615M c3615S 2) c3615tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c3615tll c3615tlr (by decide +kernel) c3615tll_closed c3615tlr_closed
theorem c3615trl_closed : every (GhostNGram.checkLocal c3615M c3615S 2) c3615trl.values = true := by
  decide +kernel
theorem c3615trr_closed : every (GhostNGram.checkLocal c3615M c3615S 2) c3615trr.values = true := by
  decide +kernel
theorem c3615tr_closed : every (GhostNGram.checkLocal c3615M c3615S 2) c3615tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258255) c3615trl c3615trr (by decide +kernel) c3615trl_closed c3615trr_closed
theorem c3615t_closed : every (GhostNGram.checkLocal c3615M c3615S 2) c3615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c3615tl c3615tr (by decide +kernel) c3615tl_closed c3615tr_closed
noncomputable def c3615 : VerifiedNonhalting4 := ⟨c3615M,
  GhostNGram.check_neverHalts c3615M c3615S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3615t_closed)⟩
noncomputable def c3616M : Machine 4 := unpackMachine4 7718389457
noncomputable def c3616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c7cf1f3f3c3103c4f3cfcf3c3c00c3c300cf0cfc
noncomputable def c3616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf0ff8ffefffbc3e33fbc3233f7cfd30fbcfe
noncomputable def c3616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3616tl c3616tr
noncomputable def c3616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3616t⟩
theorem c3616tl_closed : every (GhostNGram.checkLocal c3616M c3616S 1) c3616tl.values = true := by
  decide +kernel
theorem c3616tr_closed : every (GhostNGram.checkLocal c3616M c3616S 1) c3616tr.values = true := by
  decide +kernel
theorem c3616t_closed : every (GhostNGram.checkLocal c3616M c3616S 1) c3616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3616tl c3616tr (by decide +kernel) c3616tl_closed c3616tr_closed
noncomputable def c3616 : VerifiedNonhalting4 := ⟨c3616M,
  GhostNGram.check_neverHalts c3616M c3616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3616t_closed)⟩
noncomputable def c3617M : Machine 4 := unpackMachine4 8998389457
noncomputable def c3617tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fc0ccf0f33cfccf0f03c000c0f030fc0c3f03c
noncomputable def c3617tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf33d3c0f7f03d0ccf4f0f1fc3f3f031003c7f0f1
noncomputable def c3617tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61692) c3617tll c3617tlr
noncomputable def c3617trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fefc0f830fe3c3fbf0320c3f4f0fdfc3f4303e
noncomputable def c3617trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cf3cffbf3fe3c33c03fe0f3f8fcfeff3f833fe
noncomputable def c3617tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3326) c3617trl c3617trr
noncomputable def c3617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258877) c3617tl c3617tr
noncomputable def c3617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c3617t⟩
theorem c3617tll_closed : every (GhostNGram.checkLocal c3617M c3617S 2) c3617tll.values = true := by
  decide +kernel
theorem c3617tlr_closed : every (GhostNGram.checkLocal c3617M c3617S 2) c3617tlr.values = true := by
  decide +kernel
theorem c3617tl_closed : every (GhostNGram.checkLocal c3617M c3617S 2) c3617tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61692) c3617tll c3617tlr (by decide +kernel) c3617tll_closed c3617tlr_closed
theorem c3617trl_closed : every (GhostNGram.checkLocal c3617M c3617S 2) c3617trl.values = true := by
  decide +kernel
theorem c3617trr_closed : every (GhostNGram.checkLocal c3617M c3617S 2) c3617trr.values = true := by
  decide +kernel
theorem c3617tr_closed : every (GhostNGram.checkLocal c3617M c3617S 2) c3617tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3326) c3617trl c3617trr (by decide +kernel) c3617trl_closed c3617trr_closed
theorem c3617t_closed : every (GhostNGram.checkLocal c3617M c3617S 2) c3617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258877) c3617tl c3617tr (by decide +kernel) c3617tl_closed c3617tr_closed
noncomputable def c3617 : VerifiedNonhalting4 := ⟨c3617M,
  GhostNGram.check_neverHalts c3617M c3617S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3617t_closed)⟩
noncomputable def c3618M : Machine 4 := unpackMachine4 10278389457
noncomputable def c3618tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff030fc3c3f3f0fcfc3c0f03c000c0f0303c3c3f03c
noncomputable def c3618tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fd0c3f4f0fdfc3f4f03dfcff3f031003c7f03d
noncomputable def c3618tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62460) c3618tll c3618tlr
noncomputable def c3618trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fefccf830fe3c3f8333efcff7f0320c0f8f33e
noncomputable def c3618trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cf3fffbfffe3c33c0ffe0cff8f3fefcff83ffe
noncomputable def c3618tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c3618trl c3618trr
noncomputable def c3618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c3618tl c3618tr
noncomputable def c3618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3618t⟩
theorem c3618tll_closed : every (GhostNGram.checkLocal c3618M c3618S 2) c3618tll.values = true := by
  decide +kernel
theorem c3618tlr_closed : every (GhostNGram.checkLocal c3618M c3618S 2) c3618tlr.values = true := by
  decide +kernel
theorem c3618tl_closed : every (GhostNGram.checkLocal c3618M c3618S 2) c3618tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62460) c3618tll c3618tlr (by decide +kernel) c3618tll_closed c3618tlr_closed
theorem c3618trl_closed : every (GhostNGram.checkLocal c3618M c3618S 2) c3618trl.values = true := by
  decide +kernel
theorem c3618trr_closed : every (GhostNGram.checkLocal c3618M c3618S 2) c3618trr.values = true := by
  decide +kernel
theorem c3618tr_closed : every (GhostNGram.checkLocal c3618M c3618S 2) c3618tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c3618trl c3618trr (by decide +kernel) c3618trl_closed c3618trr_closed
theorem c3618t_closed : every (GhostNGram.checkLocal c3618M c3618S 2) c3618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c3618tl c3618tr (by decide +kernel) c3618tl_closed c3618tr_closed
noncomputable def c3618 : VerifiedNonhalting4 := ⟨c3618M,
  GhostNGram.check_neverHalts c3618M c3618S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3618t_closed)⟩
noncomputable def c3619M : Machine 4 := unpackMachine4 14118389457
noncomputable def c3619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4cfc00c3c30f0f3cfc
noncomputable def c3619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3ffbffe33ffcfef0c8c3e33f83fe
noncomputable def c3619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3619tl c3619tr
noncomputable def c3619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3619t⟩
theorem c3619tl_closed : every (GhostNGram.checkLocal c3619M c3619S 1) c3619tl.values = true := by
  decide +kernel
theorem c3619tr_closed : every (GhostNGram.checkLocal c3619M c3619S 1) c3619tr.values = true := by
  decide +kernel
theorem c3619t_closed : every (GhostNGram.checkLocal c3619M c3619S 1) c3619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3619tl c3619tr (by decide +kernel) c3619tl_closed c3619tr_closed
noncomputable def c3619 : VerifiedNonhalting4 := ⟨c3619M,
  GhostNGram.check_neverHalts c3619M c3619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3619t_closed)⟩
noncomputable def c3620M : Machine 4 := unpackMachine4 15398389457
noncomputable def c3620tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4cfc00c3c30f0f3cfc
noncomputable def c3620tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3ffbffe33ffcfef0c8c3e33f83fe
noncomputable def c3620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3620tl c3620tr
noncomputable def c3620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3620t⟩
theorem c3620tl_closed : every (GhostNGram.checkLocal c3620M c3620S 1) c3620tl.values = true := by
  decide +kernel
theorem c3620tr_closed : every (GhostNGram.checkLocal c3620M c3620S 1) c3620tr.values = true := by
  decide +kernel
theorem c3620t_closed : every (GhostNGram.checkLocal c3620M c3620S 1) c3620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3620tl c3620tr (by decide +kernel) c3620tl_closed c3620tr_closed
noncomputable def c3620 : VerifiedNonhalting4 := ⟨c3620M,
  GhostNGram.check_neverHalts c3620M c3620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3620t_closed)⟩
noncomputable def c3621M : Machine 4 := unpackMachine4 16678389457
noncomputable def c3621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40f1f0f4cfd33f3cfc00c3c30f0f3c31
noncomputable def c3621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3ffbffe33ffcfe30fbc3e33f83fe
noncomputable def c3621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3621tl c3621tr
noncomputable def c3621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3621t⟩
theorem c3621tl_closed : every (GhostNGram.checkLocal c3621M c3621S 1) c3621tl.values = true := by
  decide +kernel
theorem c3621tr_closed : every (GhostNGram.checkLocal c3621M c3621S 1) c3621tr.values = true := by
  decide +kernel
theorem c3621t_closed : every (GhostNGram.checkLocal c3621M c3621S 1) c3621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3621tl c3621tr (by decide +kernel) c3621tl_closed c3621tr_closed
noncomputable def c3621 : VerifiedNonhalting4 := ⟨c3621M,
  GhostNGram.check_neverHalts c3621M c3621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3621t_closed)⟩
noncomputable def c3622M : Machine 4 := unpackMachine4 20518389457
noncomputable def c3622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1f0f4ffcfff3c3133f3cfc00c3c30f0f03fc
noncomputable def c3622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcffefff8cff33fbcfef3f7c3230f83fe
noncomputable def c3622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3622tl c3622tr
noncomputable def c3622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3622t⟩
theorem c3622tl_closed : every (GhostNGram.checkLocal c3622M c3622S 1) c3622tl.values = true := by
  decide +kernel
theorem c3622tr_closed : every (GhostNGram.checkLocal c3622M c3622S 1) c3622tr.values = true := by
  decide +kernel
theorem c3622t_closed : every (GhostNGram.checkLocal c3622M c3622S 1) c3622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3622tl c3622tr (by decide +kernel) c3622tl_closed c3622tr_closed
noncomputable def c3622 : VerifiedNonhalting4 := ⟨c3622M,
  GhostNGram.check_neverHalts c3622M c3622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3622t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
