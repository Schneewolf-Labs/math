import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c2995M : Machine 4 := unpackMachine4 7843333497
noncomputable def c2995tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7ed9b1005480ea6cc015273f66f0054d4fd9bc000001d9b10000007b894000b5ebf2900001faf18000000000600054800018000007ebe25005480fd9bc
noncomputable def c2995tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa968015ef82a5a03d7be005682a7ef8015a7a9fbe0056d6a7ef8001a039fbe00069ce7ef8015353a9b30002d7b66e4001a001fbe0006d4e7ef8
noncomputable def c2995tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22713116364) c2995tlll c2995tllr
noncomputable def c2995tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4b7c739ea752df54e7a9d4b7c0002a752df0007a9d4b7c039ea7400000032810001d78ca04a969eb5ef82a5b53d7be0a9682b5ef82a5b5ad7be00df000038d
noncomputable def c2995tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x28003da5000003f5ed52df02b5a9d4b7c7ad6a752df56b5a9d4b7c03d6a752df1cf5a9d4b7c7a9ea752df56a7a9d4b7c0056a752df54f5a9d
noncomputable def c2995tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1296814471837) c2995tlrl c2995tlrr
noncomputable def c2995tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727624670968) c2995tll c2995tlr
noncomputable def c2995trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x37d5a9cfd4adf00153f5037d539cfd40df02a73f5037c7a9cfd40df00073f5037c039cfd40549ebd7b5000b53f5ed405482bd7b501535af5ed40df1ce73f5
noncomputable def c2995trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa969ce7f2b2a5b539fcac0029faf48e2a5a001fcaca9680e7f2b2b7c7ad4fd4adf56b53f52b7c73d4fd4adf54f53f52b7c0ad4fd4002800048e
noncomputable def c2995trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 747056878581) c2995trll c2995trlr
noncomputable def c2995trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x680fdf5b001a73f7d6c05c9ebdb3f01735af6cfc0068003f5b002273f6cfc008d4fdb3f2a5a7a9fcaca96d6a7f2b002203f6cfc05c82bdb3f
noncomputable def c2995trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa999ea75772a675a9d5dca999ce75772a67539d5dca9982a75770022000edbca998007577015a0af7d6c0569ebdf5b015b5af7d6ca9980e7577
noncomputable def c2995trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1833951067) c2995trrl c2995trrr
noncomputable def c2995tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727597088555) c2995trl c2995trr
noncomputable def c2995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 30398389) c2995tl c2995tr
noncomputable def c2995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 23 3 5 0x15af4f5e82bda9fa73f407ed6b53d6a0ad6a7a9cf501ea0054fd7d6a73d4e0a9ea739ce701ce001c0018000), (unpackWindows 6 3 5 0xa9680ad001a02a40028000), c2995t⟩
theorem c2995tlll_closed : every (GhostNGram.checkLocal c2995M c2995S 2) c2995tlll.values = true := by
  decide +kernel
theorem c2995tllr_closed : every (GhostNGram.checkLocal c2995M c2995S 2) c2995tllr.values = true := by
  decide +kernel
theorem c2995tll_closed : every (GhostNGram.checkLocal c2995M c2995S 2) c2995tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22713116364) c2995tlll c2995tllr (by decide +kernel) c2995tlll_closed c2995tllr_closed
theorem c2995tlrl_closed : every (GhostNGram.checkLocal c2995M c2995S 2) c2995tlrl.values = true := by
  decide +kernel
theorem c2995tlrr_closed : every (GhostNGram.checkLocal c2995M c2995S 2) c2995tlrr.values = true := by
  decide +kernel
theorem c2995tlr_closed : every (GhostNGram.checkLocal c2995M c2995S 2) c2995tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1296814471837) c2995tlrl c2995tlrr (by decide +kernel) c2995tlrl_closed c2995tlrr_closed
theorem c2995tl_closed : every (GhostNGram.checkLocal c2995M c2995S 2) c2995tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727624670968) c2995tll c2995tlr (by decide +kernel) c2995tll_closed c2995tlr_closed
theorem c2995trll_closed : every (GhostNGram.checkLocal c2995M c2995S 2) c2995trll.values = true := by
  decide +kernel
theorem c2995trlr_closed : every (GhostNGram.checkLocal c2995M c2995S 2) c2995trlr.values = true := by
  decide +kernel
theorem c2995trl_closed : every (GhostNGram.checkLocal c2995M c2995S 2) c2995trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 747056878581) c2995trll c2995trlr (by decide +kernel) c2995trll_closed c2995trlr_closed
theorem c2995trrl_closed : every (GhostNGram.checkLocal c2995M c2995S 2) c2995trrl.values = true := by
  decide +kernel
theorem c2995trrr_closed : every (GhostNGram.checkLocal c2995M c2995S 2) c2995trrr.values = true := by
  decide +kernel
theorem c2995trr_closed : every (GhostNGram.checkLocal c2995M c2995S 2) c2995trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1833951067) c2995trrl c2995trrr (by decide +kernel) c2995trrl_closed c2995trrr_closed
theorem c2995tr_closed : every (GhostNGram.checkLocal c2995M c2995S 2) c2995tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727597088555) c2995trl c2995trr (by decide +kernel) c2995trl_closed c2995trr_closed
theorem c2995t_closed : every (GhostNGram.checkLocal c2995M c2995S 2) c2995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 30398389) c2995tl c2995tr (by decide +kernel) c2995tl_closed c2995tr_closed
noncomputable def c2995 : VerifiedNonhalting4 := ⟨c2995M,
  GhostNGram.check_neverHalts c2995M c2995S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2995t_closed)⟩
noncomputable def c2996M : Machine 4 := unpackMachine4 8547333497
noncomputable def c2996tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0f3c00c3c300cf3f3c
noncomputable def c2996tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fcf3333fc3e33f7cfd30f8cf3
noncomputable def c2996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2996tl c2996tr
noncomputable def c2996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2996t⟩
theorem c2996tl_closed : every (GhostNGram.checkLocal c2996M c2996S 1) c2996tl.values = true := by
  decide +kernel
theorem c2996tr_closed : every (GhostNGram.checkLocal c2996M c2996S 1) c2996tr.values = true := by
  decide +kernel
theorem c2996t_closed : every (GhostNGram.checkLocal c2996M c2996S 1) c2996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2996tl c2996tr (by decide +kernel) c2996tl_closed c2996tr_closed
noncomputable def c2996 : VerifiedNonhalting4 := ⟨c2996M,
  GhostNGram.check_neverHalts c2996M c2996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2996t_closed)⟩
noncomputable def c2997M : Machine 4 := unpackMachine4 9571333497
noncomputable def c2997tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3c3cfcf00fc03c3cf000c3c30fcc3ff0
noncomputable def c2997tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf4c3df0f433d03c43f10ff0ffcfff003d
noncomputable def c2997tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2997tll c2997tlr
noncomputable def c2997trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0ccfe3ffbc03fff4c3e33f7cfd3ff4f3e
noncomputable def c2997trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cf0fff0cc0ff03ff0f
noncomputable def c2997tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c2997trl c2997trr
noncomputable def c2997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2997tl c2997tr
noncomputable def c2997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2997t⟩
theorem c2997tll_closed : every (GhostNGram.checkLocal c2997M c2997S 1) c2997tll.values = true := by
  decide +kernel
theorem c2997tlr_closed : every (GhostNGram.checkLocal c2997M c2997S 1) c2997tlr.values = true := by
  decide +kernel
theorem c2997tl_closed : every (GhostNGram.checkLocal c2997M c2997S 1) c2997tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2997tll c2997tlr (by decide +kernel) c2997tll_closed c2997tlr_closed
theorem c2997trl_closed : every (GhostNGram.checkLocal c2997M c2997S 1) c2997trl.values = true := by
  decide +kernel
theorem c2997trr_closed : every (GhostNGram.checkLocal c2997M c2997S 1) c2997trr.values = true := by
  decide +kernel
theorem c2997tr_closed : every (GhostNGram.checkLocal c2997M c2997S 1) c2997tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c2997trl c2997trr (by decide +kernel) c2997trl_closed c2997trr_closed
theorem c2997t_closed : every (GhostNGram.checkLocal c2997M c2997S 1) c2997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2997tl c2997tr (by decide +kernel) c2997tl_closed c2997tr_closed
noncomputable def c2997 : VerifiedNonhalting4 := ⟨c2997M,
  GhostNGram.check_neverHalts c2997M c2997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2997t_closed)⟩
noncomputable def c2998M : Machine 4 := unpackMachine4 10211333497
noncomputable def c2998tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3c3cfcf00fc03c3cf000c3c30fcc3ff0
noncomputable def c2998tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf4c3df0f433d03c43f10ff0ffcfff003d
noncomputable def c2998tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2998tll c2998tlr
noncomputable def c2998trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccccfe3ffbc33fff4c3e33f7cfd3ff4f3e
noncomputable def c2998trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cf0fffccc0ff03ff0f
noncomputable def c2998tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2998trl c2998trr
noncomputable def c2998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2998tl c2998tr
noncomputable def c2998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2998t⟩
theorem c2998tll_closed : every (GhostNGram.checkLocal c2998M c2998S 1) c2998tll.values = true := by
  decide +kernel
theorem c2998tlr_closed : every (GhostNGram.checkLocal c2998M c2998S 1) c2998tlr.values = true := by
  decide +kernel
theorem c2998tl_closed : every (GhostNGram.checkLocal c2998M c2998S 1) c2998tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2998tll c2998tlr (by decide +kernel) c2998tll_closed c2998tlr_closed
theorem c2998trl_closed : every (GhostNGram.checkLocal c2998M c2998S 1) c2998trl.values = true := by
  decide +kernel
theorem c2998trr_closed : every (GhostNGram.checkLocal c2998M c2998S 1) c2998trr.values = true := by
  decide +kernel
theorem c2998tr_closed : every (GhostNGram.checkLocal c2998M c2998S 1) c2998tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2998trl c2998trr (by decide +kernel) c2998trl_closed c2998trr_closed
theorem c2998t_closed : every (GhostNGram.checkLocal c2998M c2998S 1) c2998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2998tl c2998tr (by decide +kernel) c2998tl_closed c2998tr_closed
noncomputable def c2998 : VerifiedNonhalting4 := ⟨c2998M,
  GhostNGram.check_neverHalts c2998M c2998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2998t_closed)⟩
noncomputable def c2999M : Machine 4 := unpackMachine4 10275333497
noncomputable def c2999tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc0fff03cfc3f3f003fc0f0f0fc3c3f030000c0f0300c3c033f0
noncomputable def c2999tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3f403fd003c40ff10c3f40ffc0fff033fc3c3f003fc3cff0fffc
noncomputable def c2999tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c2999tll c2999tlr
noncomputable def c2999trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcf8ff3e0ccf8f33e03cf8303e3c0f83ffd3cff40ffd3fff4033e
noncomputable def c2999trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcffff3cf3cffcf3c3fcf3c33ff0cf0fffbf00f0c33c33cf
noncomputable def c2999tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c2999trl c2999trr
noncomputable def c2999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c2999tl c2999tr
noncomputable def c2999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2999t⟩
theorem c2999tll_closed : every (GhostNGram.checkLocal c2999M c2999S 2) c2999tll.values = true := by
  decide +kernel
theorem c2999tlr_closed : every (GhostNGram.checkLocal c2999M c2999S 2) c2999tlr.values = true := by
  decide +kernel
theorem c2999tl_closed : every (GhostNGram.checkLocal c2999M c2999S 2) c2999tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c2999tll c2999tlr (by decide +kernel) c2999tll_closed c2999tlr_closed
theorem c2999trl_closed : every (GhostNGram.checkLocal c2999M c2999S 2) c2999trl.values = true := by
  decide +kernel
theorem c2999trr_closed : every (GhostNGram.checkLocal c2999M c2999S 2) c2999trr.values = true := by
  decide +kernel
theorem c2999tr_closed : every (GhostNGram.checkLocal c2999M c2999S 2) c2999tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c2999trl c2999trr (by decide +kernel) c2999trl_closed c2999trr_closed
theorem c2999t_closed : every (GhostNGram.checkLocal c2999M c2999S 2) c2999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c2999tl c2999tr (by decide +kernel) c2999tl_closed c2999tr_closed
noncomputable def c2999 : VerifiedNonhalting4 := ⟨c2999M,
  GhostNGram.check_neverHalts c2999M c2999S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2999t_closed)⟩
noncomputable def c3000M : Machine 4 := unpackMachine4 15395493497
noncomputable def c3000tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4ffcfff3c3133f3cfc00c3030f0c03fc
noncomputable def c3000tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc3ef0fccfff3f7c02f3c7c3d33f4c3e
noncomputable def c3000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c3000tl c3000tr
noncomputable def c3000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3000t⟩
theorem c3000tl_closed : every (GhostNGram.checkLocal c3000M c3000S 1) c3000tl.values = true := by
  decide +kernel
theorem c3000tr_closed : every (GhostNGram.checkLocal c3000M c3000S 1) c3000tr.values = true := by
  decide +kernel
theorem c3000t_closed : every (GhostNGram.checkLocal c3000M c3000S 1) c3000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c3000tl c3000tr (by decide +kernel) c3000tl_closed c3000tr_closed
noncomputable def c3000 : VerifiedNonhalting4 := ⟨c3000M,
  GhostNGram.check_neverHalts c3000M c3000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3000t_closed)⟩
noncomputable def c3001M : Machine 4 := unpackMachine4 15395653497
noncomputable def c3001tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c4ffcfff3031f3f03fc00c3c3033f33fc
noncomputable def c3001tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ef0fccfff3f4c02c3c7c3d33f7c02
noncomputable def c3001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3001tl c3001tr
noncomputable def c3001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3001t⟩
theorem c3001tl_closed : every (GhostNGram.checkLocal c3001M c3001S 1) c3001tl.values = true := by
  decide +kernel
theorem c3001tr_closed : every (GhostNGram.checkLocal c3001M c3001S 1) c3001tr.values = true := by
  decide +kernel
theorem c3001t_closed : every (GhostNGram.checkLocal c3001M c3001S 1) c3001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3001tl c3001tr (by decide +kernel) c3001tl_closed c3001tr_closed
noncomputable def c3001 : VerifiedNonhalting4 := ⟨c3001M,
  GhostNGram.check_neverHalts c3001M c3001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3001t_closed)⟩
noncomputable def c3002M : Machine 4 := unpackMachine4 15395813497
noncomputable def c3002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4ffcfff3c31f3f03fc00c3c3033f33fc
noncomputable def c3002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ef0fccff000b002f0f4cfdf3f7c02
noncomputable def c3002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3002tl c3002tr
noncomputable def c3002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3002t⟩
theorem c3002tl_closed : every (GhostNGram.checkLocal c3002M c3002S 1) c3002tl.values = true := by
  decide +kernel
theorem c3002tr_closed : every (GhostNGram.checkLocal c3002M c3002S 1) c3002tr.values = true := by
  decide +kernel
theorem c3002t_closed : every (GhostNGram.checkLocal c3002M c3002S 1) c3002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3002tl c3002tr (by decide +kernel) c3002tl_closed c3002tr_closed
noncomputable def c3002 : VerifiedNonhalting4 := ⟨c3002M,
  GhostNGram.check_neverHalts c3002M c3002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3002t_closed)⟩
noncomputable def c3003M : Machine 4 := unpackMachine4 15396453497
noncomputable def c3003tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4ffcfff3c3133f3cfc00c3c3003f03fc
noncomputable def c3003tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ffc02f0f4cfdf3f4c3e
noncomputable def c3003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c3003tl c3003tr
noncomputable def c3003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3003t⟩
theorem c3003tl_closed : every (GhostNGram.checkLocal c3003M c3003S 1) c3003tl.values = true := by
  decide +kernel
theorem c3003tr_closed : every (GhostNGram.checkLocal c3003M c3003S 1) c3003tr.values = true := by
  decide +kernel
theorem c3003t_closed : every (GhostNGram.checkLocal c3003M c3003S 1) c3003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c3003tl c3003tr (by decide +kernel) c3003tl_closed c3003tr_closed
noncomputable def c3003 : VerifiedNonhalting4 := ⟨c3003M,
  GhostNGram.check_neverHalts c3003M c3003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3003t_closed)⟩
noncomputable def c3004M : Machine 4 := unpackMachine4 15396613497
noncomputable def c3004tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13ff3ffcf0c7cfc00c3c3033f03fc
noncomputable def c3004tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fcc3e33f7cfdf00bc3e
noncomputable def c3004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3004tl c3004tr
noncomputable def c3004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3004t⟩
theorem c3004tl_closed : every (GhostNGram.checkLocal c3004M c3004S 1) c3004tl.values = true := by
  decide +kernel
theorem c3004tr_closed : every (GhostNGram.checkLocal c3004M c3004S 1) c3004tr.values = true := by
  decide +kernel
theorem c3004t_closed : every (GhostNGram.checkLocal c3004M c3004S 1) c3004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3004tl c3004tr (by decide +kernel) c3004tl_closed c3004tr_closed
noncomputable def c3004 : VerifiedNonhalting4 := ⟨c3004M,
  GhostNGram.check_neverHalts c3004M c3004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3004t_closed)⟩
noncomputable def c3005M : Machine 4 := unpackMachine4 15396773497
noncomputable def c3005tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13ff3ffcf0c7cfc00c3c3033f03fc
noncomputable def c3005tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fcc3e33f7cfdf008c3f
noncomputable def c3005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3005tl c3005tr
noncomputable def c3005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3005t⟩
theorem c3005tl_closed : every (GhostNGram.checkLocal c3005M c3005S 1) c3005tl.values = true := by
  decide +kernel
theorem c3005tr_closed : every (GhostNGram.checkLocal c3005M c3005S 1) c3005tr.values = true := by
  decide +kernel
theorem c3005t_closed : every (GhostNGram.checkLocal c3005M c3005S 1) c3005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3005tl c3005tr (by decide +kernel) c3005tl_closed c3005tr_closed
noncomputable def c3005 : VerifiedNonhalting4 := ⟨c3005M,
  GhostNGram.check_neverHalts c3005M c3005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3005t_closed)⟩
noncomputable def c3006M : Machine 4 := unpackMachine4 15397093497
noncomputable def c3006tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4ffcfff3cfc00c3c3033f03fc
noncomputable def c3006tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc32f0f4cfdf3f4c3e
noncomputable def c3006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3006tl c3006tr
noncomputable def c3006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3006t⟩
theorem c3006tl_closed : every (GhostNGram.checkLocal c3006M c3006S 1) c3006tl.values = true := by
  decide +kernel
theorem c3006tr_closed : every (GhostNGram.checkLocal c3006M c3006S 1) c3006tr.values = true := by
  decide +kernel
theorem c3006t_closed : every (GhostNGram.checkLocal c3006M c3006S 1) c3006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3006tl c3006tr (by decide +kernel) c3006tl_closed c3006tr_closed
noncomputable def c3006 : VerifiedNonhalting4 := ⟨c3006M,
  GhostNGram.check_neverHalts c3006M c3006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3006t_closed)⟩
noncomputable def c3007M : Machine 4 := unpackMachine4 15397253497
noncomputable def c3007tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4ffcfff3cfc00c3c3033f03fc
noncomputable def c3007tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc32f0f4cfdf3f4c3e
noncomputable def c3007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3007tl c3007tr
noncomputable def c3007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3007t⟩
theorem c3007tl_closed : every (GhostNGram.checkLocal c3007M c3007S 1) c3007tl.values = true := by
  decide +kernel
theorem c3007tr_closed : every (GhostNGram.checkLocal c3007M c3007S 1) c3007tr.values = true := by
  decide +kernel
theorem c3007t_closed : every (GhostNGram.checkLocal c3007M c3007S 1) c3007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3007tl c3007tr (by decide +kernel) c3007tl_closed c3007tr_closed
noncomputable def c3007 : VerifiedNonhalting4 := ⟨c3007M,
  GhostNGram.check_neverHalts c3007M c3007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3007t_closed)⟩
noncomputable def c3008M : Machine 4 := unpackMachine4 15397413497
noncomputable def c3008tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4ffcfff3cfc00c3c3033f03fc
noncomputable def c3008tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc32f0f4cfdf3f4c3e
noncomputable def c3008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3008tl c3008tr
noncomputable def c3008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3008t⟩
theorem c3008tl_closed : every (GhostNGram.checkLocal c3008M c3008S 1) c3008tl.values = true := by
  decide +kernel
theorem c3008tr_closed : every (GhostNGram.checkLocal c3008M c3008S 1) c3008tr.values = true := by
  decide +kernel
theorem c3008t_closed : every (GhostNGram.checkLocal c3008M c3008S 1) c3008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3008tl c3008tr (by decide +kernel) c3008tl_closed c3008tr_closed
noncomputable def c3008 : VerifiedNonhalting4 := ⟨c3008M,
  GhostNGram.check_neverHalts c3008M c3008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3008t_closed)⟩
noncomputable def c3009M : Machine 4 := unpackMachine4 15397893497
noncomputable def c3009tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4ffcfff3cfc00c3c3033f03fc
noncomputable def c3009tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc32f0f4cfdf3f4c3e
noncomputable def c3009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3009tl c3009tr
noncomputable def c3009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3009t⟩
theorem c3009tl_closed : every (GhostNGram.checkLocal c3009M c3009S 1) c3009tl.values = true := by
  decide +kernel
theorem c3009tr_closed : every (GhostNGram.checkLocal c3009M c3009S 1) c3009tr.values = true := by
  decide +kernel
theorem c3009t_closed : every (GhostNGram.checkLocal c3009M c3009S 1) c3009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3009tl c3009tr (by decide +kernel) c3009tl_closed c3009tr_closed
noncomputable def c3009 : VerifiedNonhalting4 := ⟨c3009M,
  GhostNGram.check_neverHalts c3009M c3009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3009t_closed)⟩
noncomputable def c3010M : Machine 4 := unpackMachine4 15398053497
noncomputable def c3010tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4ffcfff3cfc00c3c3033f03fc
noncomputable def c3010tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc32f0f4cfdf3f4c3e
noncomputable def c3010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3010tl c3010tr
noncomputable def c3010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3010t⟩
theorem c3010tl_closed : every (GhostNGram.checkLocal c3010M c3010S 1) c3010tl.values = true := by
  decide +kernel
theorem c3010tr_closed : every (GhostNGram.checkLocal c3010M c3010S 1) c3010tr.values = true := by
  decide +kernel
theorem c3010t_closed : every (GhostNGram.checkLocal c3010M c3010S 1) c3010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3010tl c3010tr (by decide +kernel) c3010tl_closed c3010tr_closed
noncomputable def c3010 : VerifiedNonhalting4 := ⟨c3010M,
  GhostNGram.check_neverHalts c3010M c3010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3010t_closed)⟩
noncomputable def c3011M : Machine 4 := unpackMachine4 15398373497
noncomputable def c3011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4ffcfff3cfc00c3c3033f03fc
noncomputable def c3011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc32f0f4cfdf3f4c3e
noncomputable def c3011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3011tl c3011tr
noncomputable def c3011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3011t⟩
theorem c3011tl_closed : every (GhostNGram.checkLocal c3011M c3011S 1) c3011tl.values = true := by
  decide +kernel
theorem c3011tr_closed : every (GhostNGram.checkLocal c3011M c3011S 1) c3011tr.values = true := by
  decide +kernel
theorem c3011t_closed : every (GhostNGram.checkLocal c3011M c3011S 1) c3011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3011tl c3011tr (by decide +kernel) c3011tl_closed c3011tr_closed
noncomputable def c3011 : VerifiedNonhalting4 := ⟨c3011M,
  GhostNGram.check_neverHalts c3011M c3011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3011t_closed)⟩
noncomputable def c3012M : Machine 4 := unpackMachine4 16675333497
noncomputable def c3012t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff3f4c3ef0fbffc03c43fc00c3c303ff0cfd
noncomputable def c3012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3012t⟩
theorem c3012t_closed : every (GhostNGram.checkLocal c3012M c3012S 1) c3012t.values = true := by
  decide +kernel
noncomputable def c3012 : VerifiedNonhalting4 := ⟨c3012M,
  GhostNGram.check_neverHalts c3012M c3012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3012t_closed)⟩
noncomputable def c3013M : Machine 4 := unpackMachine4 20515333497
noncomputable def c3013t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff33f4c3e0ff0030f0c00f1
noncomputable def c3013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3013t⟩
theorem c3013t_closed : every (GhostNGram.checkLocal c3013M c3013S 1) c3013t.values = true := by
  decide +kernel
noncomputable def c3013 : VerifiedNonhalting4 := ⟨c3013M,
  GhostNGram.check_neverHalts c3013M c3013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3013t_closed)⟩
noncomputable def c3014M : Machine 4 := unpackMachine4 21795333497
noncomputable def c3014tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff4f0fd00ff40ff13fff000f10c3f40ffc0cff0f3fc3c3f000303c0c00ff000ff03ffc
noncomputable def c3014tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffffc3fff3fffcf3fffc3fc33fffcffc30ff0fffbf03f0c0f80ffd0fff4fffd0cff8f0ff
noncomputable def c3014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c3014tl c3014tr
noncomputable def c3014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3014t⟩
theorem c3014tl_closed : every (GhostNGram.checkLocal c3014M c3014S 2) c3014tl.values = true := by
  decide +kernel
theorem c3014tr_closed : every (GhostNGram.checkLocal c3014M c3014S 2) c3014tr.values = true := by
  decide +kernel
theorem c3014t_closed : every (GhostNGram.checkLocal c3014M c3014S 2) c3014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c3014tl c3014tr (by decide +kernel) c3014tl_closed c3014tr_closed
noncomputable def c3014 : VerifiedNonhalting4 := ⟨c3014M,
  GhostNGram.check_neverHalts c3014M c3014S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3014t_closed)⟩
noncomputable def c3015M : Machine 4 := unpackMachine4 23331333497
noncomputable def c3015tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40f13ff3ffcc3c7cfc0ff3c3c00c3c3033f33fc
noncomputable def c3015tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcffc00fc03f0fcffefff83fe33fbcfecff8003
noncomputable def c3015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3015tl c3015tr
noncomputable def c3015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3015t⟩
theorem c3015tl_closed : every (GhostNGram.checkLocal c3015M c3015S 1) c3015tl.values = true := by
  decide +kernel
theorem c3015tr_closed : every (GhostNGram.checkLocal c3015M c3015S 1) c3015tr.values = true := by
  decide +kernel
theorem c3015t_closed : every (GhostNGram.checkLocal c3015M c3015S 1) c3015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3015tl c3015tr (by decide +kernel) c3015tl_closed c3015tr_closed
noncomputable def c3015 : VerifiedNonhalting4 := ⟨c3015M,
  GhostNGram.check_neverHalts c3015M c3015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3015t_closed)⟩
noncomputable def c3016M : Machine 4 := unpackMachine4 23651333497
noncomputable def c3016tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd3ff3ffc03c4cfcf3f0c3c00c3c30f0f03fc
noncomputable def c3016tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc0330ffc3f0ff8ffe03f8cfef3fbffe
noncomputable def c3016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3016tl c3016tr
noncomputable def c3016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3016t⟩
theorem c3016tl_closed : every (GhostNGram.checkLocal c3016M c3016S 1) c3016tl.values = true := by
  decide +kernel
theorem c3016tr_closed : every (GhostNGram.checkLocal c3016M c3016S 1) c3016tr.values = true := by
  decide +kernel
theorem c3016t_closed : every (GhostNGram.checkLocal c3016M c3016S 1) c3016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3016tl c3016tr (by decide +kernel) c3016tl_closed c3016tr_closed
noncomputable def c3016 : VerifiedNonhalting4 := ⟨c3016M,
  GhostNGram.check_neverHalts c3016M c3016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3016t_closed)⟩
noncomputable def c3017M : Machine 4 := unpackMachine4 24291333497
noncomputable def c3017tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4ffcfff00f133f3cfc00c3c30f0f03fc
noncomputable def c3017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc33f0fccff0ff8ffe30f8cfef3fbffe
noncomputable def c3017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3017tl c3017tr
noncomputable def c3017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3017t⟩
theorem c3017tl_closed : every (GhostNGram.checkLocal c3017M c3017S 1) c3017tl.values = true := by
  decide +kernel
theorem c3017tr_closed : every (GhostNGram.checkLocal c3017M c3017S 1) c3017tr.values = true := by
  decide +kernel
theorem c3017t_closed : every (GhostNGram.checkLocal c3017M c3017S 1) c3017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3017tl c3017tr (by decide +kernel) c3017tl_closed c3017tr_closed
noncomputable def c3017 : VerifiedNonhalting4 := ⟨c3017M,
  GhostNGram.check_neverHalts c3017M c3017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3017t_closed)⟩
noncomputable def c3018M : Machine 4 := unpackMachine4 24483333497
noncomputable def c3018tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f833fe00ff40ff10c3f40ffd3fff003fc3cff00ff0000c0f0303c3f000f1
noncomputable def c3018tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffffffffc0fff3cffff3ff0fffff0ff00ffc30ff03f0ff03f3c3fc33ff
noncomputable def c3018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c3018tl c3018tr
noncomputable def c3018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3018t⟩
theorem c3018tl_closed : every (GhostNGram.checkLocal c3018M c3018S 2) c3018tl.values = true := by
  decide +kernel
theorem c3018tr_closed : every (GhostNGram.checkLocal c3018M c3018S 2) c3018tr.values = true := by
  decide +kernel
theorem c3018t_closed : every (GhostNGram.checkLocal c3018M c3018S 2) c3018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c3018tl c3018tr (by decide +kernel) c3018tl_closed c3018tr_closed
noncomputable def c3018 : VerifiedNonhalting4 := ⟨c3018M,
  GhostNGram.check_neverHalts c3018M c3018S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3018t_closed)⟩
noncomputable def c3019M : Machine 4 := unpackMachine4 24547333497
noncomputable def c3019t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3fc03ff00ff80fc33c0fc00f10c3f430fc000c0f03000ff0303e
noncomputable def c3019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c3019t⟩
theorem c3019t_closed : every (GhostNGram.checkLocal c3019M c3019S 2) c3019t.values = true := by
  decide +kernel
noncomputable def c3019 : VerifiedNonhalting4 := ⟨c3019M,
  GhostNGram.check_neverHalts c3019M c3019S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3019t_closed)⟩
noncomputable def c3020M : Machine 4 := unpackMachine4 25123333497
noncomputable def c3020t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffcc3e0fcccff03c4cfd00c3c300ff0ffd
noncomputable def c3020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3020t⟩
theorem c3020t_closed : every (GhostNGram.checkLocal c3020M c3020S 1) c3020t.values = true := by
  decide +kernel
noncomputable def c3020 : VerifiedNonhalting4 := ⟨c3020M,
  GhostNGram.check_neverHalts c3020M c3020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3020t_closed)⟩
noncomputable def c3021M : Machine 4 := unpackMachine4 25187333497
noncomputable def c3021tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfff80ff30c3f4303e0cff8f3fc3fff0f0fc000c0f03000ff000f1
noncomputable def c3021tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff03ffc3fff00ffc33ff0c3fcf0fffc3fcf3ff
noncomputable def c3021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c3021tl c3021tr
noncomputable def c3021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3021t⟩
theorem c3021tl_closed : every (GhostNGram.checkLocal c3021M c3021S 2) c3021tl.values = true := by
  decide +kernel
theorem c3021tr_closed : every (GhostNGram.checkLocal c3021M c3021S 2) c3021tr.values = true := by
  decide +kernel
theorem c3021t_closed : every (GhostNGram.checkLocal c3021M c3021S 2) c3021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c3021tl c3021tr (by decide +kernel) c3021tl_closed c3021tr_closed
noncomputable def c3021 : VerifiedNonhalting4 := ⟨c3021M,
  GhostNGram.check_neverHalts c3021M c3021S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3021t_closed)⟩
noncomputable def c3022M : Machine 4 := unpackMachine4 2595973577
noncomputable def c3022tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc43fcfff00f10fc3c3c00c3c3003c3cfc
noncomputable def c3022tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33f8ffe033c3c203f4cfd0ff4c3e
noncomputable def c3022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c3022tl c3022tr
noncomputable def c3022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3022t⟩
theorem c3022tl_closed : every (GhostNGram.checkLocal c3022M c3022S 1) c3022tl.values = true := by
  decide +kernel
theorem c3022tr_closed : every (GhostNGram.checkLocal c3022M c3022S 1) c3022tr.values = true := by
  decide +kernel
theorem c3022t_closed : every (GhostNGram.checkLocal c3022M c3022S 1) c3022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c3022tl c3022tr (by decide +kernel) c3022tl_closed c3022tr_closed
noncomputable def c3022 : VerifiedNonhalting4 := ⟨c3022M,
  GhostNGram.check_neverHalts c3022M c3022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3022t_closed)⟩
noncomputable def c3023M : Machine 4 := unpackMachine4 3875973577
noncomputable def c3023tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00f1f3f03fc3ff0c3cf0f3c3000c0c300fc0cfc
noncomputable def c3023tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3ccfe0ff8ffe00f8c3e03f4cfd0f080fe
noncomputable def c3023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3023tl c3023tr
noncomputable def c3023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3023t⟩
theorem c3023tl_closed : every (GhostNGram.checkLocal c3023M c3023S 1) c3023tl.values = true := by
  decide +kernel
theorem c3023tr_closed : every (GhostNGram.checkLocal c3023M c3023S 1) c3023tr.values = true := by
  decide +kernel
theorem c3023t_closed : every (GhostNGram.checkLocal c3023M c3023S 1) c3023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3023tl c3023tr (by decide +kernel) c3023tl_closed c3023tr_closed
noncomputable def c3023 : VerifiedNonhalting4 := ⟨c3023M,
  GhostNGram.check_neverHalts c3023M c3023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3023t_closed)⟩
noncomputable def c3024M : Machine 4 := unpackMachine4 15395973577
noncomputable def c3024t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff3ff43c230f80f130f40fc00c3c300ff0cfd
noncomputable def c3024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3024t⟩
theorem c3024t_closed : every (GhostNGram.checkLocal c3024M c3024S 1) c3024t.values = true := by
  decide +kernel
noncomputable def c3024 : VerifiedNonhalting4 := ⟨c3024M,
  GhostNGram.check_neverHalts c3024M c3024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3024t_closed)⟩
noncomputable def c3025M : Machine 4 := unpackMachine4 16675973577
noncomputable def c3025t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff33f83c230f8ffe03c43fcfff3c3c00c3c30f3f0cfd
noncomputable def c3025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3025t⟩
theorem c3025t_closed : every (GhostNGram.checkLocal c3025M c3025S 1) c3025t.values = true := by
  decide +kernel
noncomputable def c3025 : VerifiedNonhalting4 := ⟨c3025M,
  GhostNGram.check_neverHalts c3025M c3025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3025t_closed)⟩
noncomputable def c3026M : Machine 4 := unpackMachine4 100773577
noncomputable def c3026t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccfe3ff83c20fc4cfd30fbffcf3f03fc0fc0030f0c00f0f0f00f1
noncomputable def c3026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3026t⟩
theorem c3026t_closed : every (GhostNGram.checkLocal c3026M c3026S 1) c3026t.values = true := by
  decide +kernel
noncomputable def c3026 : VerifiedNonhalting4 := ⟨c3026M,
  GhostNGram.check_neverHalts c3026M c3026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3026t_closed)⟩
noncomputable def c3027M : Machine 4 := unpackMachine4 164773577
noncomputable def c3027t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff830330f8cfd0f08cfe03c43fcfff3c3c00c3c30f3f03f1
noncomputable def c3027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3027t⟩
theorem c3027t_closed : every (GhostNGram.checkLocal c3027M c3027S 1) c3027t.values = true := by
  decide +kernel
noncomputable def c3027 : VerifiedNonhalting4 := ⟨c3027M,
  GhostNGram.check_neverHalts c3027M c3027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3027t_closed)⟩
noncomputable def c3028M : Machine 4 := unpackMachine4 228773577
noncomputable def c3028t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30303083c230f80f100c3c300ff0cfd
noncomputable def c3028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3028t⟩
theorem c3028t_closed : every (GhostNGram.checkLocal c3028M c3028S 1) c3028t.values = true := by
  decide +kernel
noncomputable def c3028 : VerifiedNonhalting4 := ⟨c3028M,
  GhostNGram.check_neverHalts c3028M c3028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3028t_closed)⟩
noncomputable def c3029M : Machine 4 := unpackMachine4 420773577
noncomputable def c3029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e0c0c3c233f4ffd30fbff00ff3f3000c3c30f3c00f1
noncomputable def c3029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3029t⟩
theorem c3029t_closed : every (GhostNGram.checkLocal c3029M c3029S 1) c3029t.values = true := by
  decide +kernel
noncomputable def c3029 : VerifiedNonhalting4 := ⟨c3029M,
  GhostNGram.check_neverHalts c3029M c3029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3029t_closed)⟩
noncomputable def c3030M : Machine 4 := unpackMachine4 548773577
noncomputable def c3030t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033cf80030f08ffd0008c3e03c7ff00ff3f3000c3c30f3c0cfd
noncomputable def c3030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3030t⟩
theorem c3030t_closed : every (GhostNGram.checkLocal c3030M c3030S 1) c3030t.values = true := by
  decide +kernel
noncomputable def c3030 : VerifiedNonhalting4 := ⟨c3030M,
  GhostNGram.check_neverHalts c3030M c3030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3030t_closed)⟩
noncomputable def c3031M : Machine 4 := unpackMachine4 612773577
noncomputable def c3031t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30330f8ffd0f08f3e03c7ff00ff3f3000c3c30f3c0cfd
noncomputable def c3031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3031t⟩
theorem c3031t_closed : every (GhostNGram.checkLocal c3031M c3031S 1) c3031t.values = true := by
  decide +kernel
noncomputable def c3031 : VerifiedNonhalting4 := ⟨c3031M,
  GhostNGram.check_neverHalts c3031M c3031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3031t_closed)⟩
noncomputable def c3032M : Machine 4 := unpackMachine4 740773577
noncomputable def c3032tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf0f3cfc0ff03f000c3c3033c0ff0
noncomputable def c3032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccccfe3ff83c20fc4cfd0ff4c3e
noncomputable def c3032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3032tl c3032tr
noncomputable def c3032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3032t⟩
theorem c3032tl_closed : every (GhostNGram.checkLocal c3032M c3032S 1) c3032tl.values = true := by
  decide +kernel
theorem c3032tr_closed : every (GhostNGram.checkLocal c3032M c3032S 1) c3032tr.values = true := by
  decide +kernel
theorem c3032t_closed : every (GhostNGram.checkLocal c3032M c3032S 1) c3032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3032tl c3032tr (by decide +kernel) c3032tl_closed c3032tr_closed
noncomputable def c3032 : VerifiedNonhalting4 := ⟨c3032M,
  GhostNGram.check_neverHalts c3032M c3032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3032t_closed)⟩
noncomputable def c3033M : Machine 4 := unpackMachine4 804773577
noncomputable def c3033tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf13fc4ffcfff00f133f3cfc00c3c30f0f03fc
noncomputable def c3033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc3fe3ffbffef0f8cfef3f43c230fbcfe
noncomputable def c3033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3033tl c3033tr
noncomputable def c3033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3033t⟩
theorem c3033tl_closed : every (GhostNGram.checkLocal c3033M c3033S 1) c3033tl.values = true := by
  decide +kernel
theorem c3033tr_closed : every (GhostNGram.checkLocal c3033M c3033S 1) c3033tr.values = true := by
  decide +kernel
theorem c3033t_closed : every (GhostNGram.checkLocal c3033M c3033S 1) c3033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3033tl c3033tr (by decide +kernel) c3033tl_closed c3033tr_closed
noncomputable def c3033 : VerifiedNonhalting4 := ⟨c3033M,
  GhostNGram.check_neverHalts c3033M c3033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3033t_closed)⟩
noncomputable def c3034M : Machine 4 := unpackMachine4 1060773577
noncomputable def c3034tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfc03c3cf000c3c30fcc3ff0
noncomputable def c3034tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccf3e33f8ffe3ff43c203c43f133f4c3e
noncomputable def c3034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c3034tl c3034tr
noncomputable def c3034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3034t⟩
theorem c3034tl_closed : every (GhostNGram.checkLocal c3034M c3034S 1) c3034tl.values = true := by
  decide +kernel
theorem c3034tr_closed : every (GhostNGram.checkLocal c3034M c3034S 1) c3034tr.values = true := by
  decide +kernel
theorem c3034t_closed : every (GhostNGram.checkLocal c3034M c3034S 1) c3034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c3034tl c3034tr (by decide +kernel) c3034tl_closed c3034tr_closed
noncomputable def c3034 : VerifiedNonhalting4 := ⟨c3034M,
  GhostNGram.check_neverHalts c3034M c3034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3034t_closed)⟩
noncomputable def c3035M : Machine 4 := unpackMachine4 1124773577
noncomputable def c3035t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e0ccc3c233f4ffd30fbff00ff3f3000c3c30f3c00f1
noncomputable def c3035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3035t⟩
theorem c3035t_closed : every (GhostNGram.checkLocal c3035M c3035S 1) c3035t.values = true := by
  decide +kernel
noncomputable def c3035 : VerifiedNonhalting4 := ⟨c3035M,
  GhostNGram.check_neverHalts c3035M c3035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3035t_closed)⟩
noncomputable def c3036M : Machine 4 := unpackMachine4 1188773577
noncomputable def c3036t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf83330f08ffd0308c3e03c7ff00ff3f3000c3c30f3c0cfd
noncomputable def c3036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3036t⟩
theorem c3036t_closed : every (GhostNGram.checkLocal c3036M c3036S 1) c3036t.values = true := by
  decide +kernel
noncomputable def c3036 : VerifiedNonhalting4 := ⟨c3036M,
  GhostNGram.check_neverHalts c3036M c3036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3036t_closed)⟩
noncomputable def c3037M : Machine 4 := unpackMachine4 1252773577
noncomputable def c3037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30ccc0f330f8ffd0f08f3e03c7ff00ff3f3000c3c30f3c0cfd
noncomputable def c3037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3037t⟩
theorem c3037t_closed : every (GhostNGram.checkLocal c3037M c3037S 1) c3037t.values = true := by
  decide +kernel
noncomputable def c3037 : VerifiedNonhalting4 := ⟨c3037M,
  GhostNGram.check_neverHalts c3037M c3037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3037t_closed)⟩
noncomputable def c3038M : Machine 4 := unpackMachine4 2597573577
noncomputable def c3038tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc7cfc0ff3ffc0fc0ff000c3c3033c3c3c
noncomputable def c3038tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3ccfe3ff8ccfcff43f2c3f4cfd0ff4c3e
noncomputable def c3038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c3038tl c3038tr
noncomputable def c3038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3038t⟩
theorem c3038tl_closed : every (GhostNGram.checkLocal c3038M c3038S 1) c3038tl.values = true := by
  decide +kernel
theorem c3038tr_closed : every (GhostNGram.checkLocal c3038M c3038S 1) c3038tr.values = true := by
  decide +kernel
theorem c3038t_closed : every (GhostNGram.checkLocal c3038M c3038S 1) c3038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c3038tl c3038tr (by decide +kernel) c3038tl_closed c3038tr_closed
noncomputable def c3038 : VerifiedNonhalting4 := ⟨c3038M,
  GhostNGram.check_neverHalts c3038M c3038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3038t_closed)⟩
noncomputable def c3039M : Machine 4 := unpackMachine4 3877573577
noncomputable def c3039tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f3ff030f3c3c0fc33f000c0c30f0c0ff0
noncomputable def c3039tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f73f13fc7ff103c70f1cff0ffcfff03f1
noncomputable def c3039tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c3039tll c3039tlr
noncomputable def c3039trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e30fb3f23fcbff23ff7ffdf3f43fdcff43f2
noncomputable def c3039trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fffe333fccf0ffb3fec3f8cfef3f8ffe
noncomputable def c3039tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c3039trl c3039trr
noncomputable def c3039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3039tl c3039tr
noncomputable def c3039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3039t⟩
theorem c3039tll_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039tll.values = true := by
  decide +kernel
theorem c3039tlr_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039tlr.values = true := by
  decide +kernel
theorem c3039tl_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c3039tll c3039tlr (by decide +kernel) c3039tll_closed c3039tlr_closed
theorem c3039trl_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039trl.values = true := by
  decide +kernel
theorem c3039trr_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039trr.values = true := by
  decide +kernel
theorem c3039tr_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c3039trl c3039trr (by decide +kernel) c3039trl_closed c3039trr_closed
theorem c3039t_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3039tl c3039tr (by decide +kernel) c3039tl_closed c3039tr_closed
noncomputable def c3039 : VerifiedNonhalting4 := ⟨c3039M,
  GhostNGram.check_neverHalts c3039M c3039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3039t_closed)⟩
noncomputable def c3040M : Machine 4 := unpackMachine4 15397573577
noncomputable def c3040t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0ff8cff0fcbcfdfff4c3ef0f4ffc03c4cfc00c3c300ff0cfd
noncomputable def c3040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3040t⟩
theorem c3040t_closed : every (GhostNGram.checkLocal c3040M c3040S 1) c3040t.values = true := by
  decide +kernel
noncomputable def c3040 : VerifiedNonhalting4 := ⟨c3040M,
  GhostNGram.check_neverHalts c3040M c3040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3040t_closed)⟩
noncomputable def c3041M : Machine 4 := unpackMachine4 16677573577
noncomputable def c3041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4ffcfff00f133f3cfc00c3c30f0f03fc
noncomputable def c3041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcffefff8cff33fbcfe0fc8c3ef0f83fe
noncomputable def c3041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3041tl c3041tr
noncomputable def c3041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3041t⟩
theorem c3041tl_closed : every (GhostNGram.checkLocal c3041M c3041S 1) c3041tl.values = true := by
  decide +kernel
theorem c3041tr_closed : every (GhostNGram.checkLocal c3041M c3041S 1) c3041tr.values = true := by
  decide +kernel
theorem c3041t_closed : every (GhostNGram.checkLocal c3041M c3041S 1) c3041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3041tl c3041tr (by decide +kernel) c3041tl_closed c3041tr_closed
noncomputable def c3041 : VerifiedNonhalting4 := ⟨c3041M,
  GhostNGram.check_neverHalts c3041M c3041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3041t_closed)⟩
noncomputable def c3042M : Machine 4 := unpackMachine4 102373577
noncomputable def c3042t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c333f43f230f83fc00c3c3003f00f1
noncomputable def c3042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3042t⟩
theorem c3042t_closed : every (GhostNGram.checkLocal c3042M c3042S 1) c3042t.values = true := by
  decide +kernel
noncomputable def c3042 : VerifiedNonhalting4 := ⟨c3042M,
  GhostNGram.check_neverHalts c3042M c3042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3042t_closed)⟩
noncomputable def c3043M : Machine 4 := unpackMachine4 166373577
noncomputable def c3043tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c43fcfff3c3c00c3c300fc3cfc
noncomputable def c3043tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccfe3ff83f203f4cfd0ff4c3e
noncomputable def c3043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3043tl c3043tr
noncomputable def c3043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3043t⟩
theorem c3043tl_closed : every (GhostNGram.checkLocal c3043M c3043S 1) c3043tl.values = true := by
  decide +kernel
theorem c3043tr_closed : every (GhostNGram.checkLocal c3043M c3043S 1) c3043tr.values = true := by
  decide +kernel
theorem c3043t_closed : every (GhostNGram.checkLocal c3043M c3043S 1) c3043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3043tl c3043tr (by decide +kernel) c3043tl_closed c3043tr_closed
noncomputable def c3043 : VerifiedNonhalting4 := ⟨c3043M,
  GhostNGram.check_neverHalts c3043M c3043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3043t_closed)⟩
noncomputable def c3044M : Machine 4 := unpackMachine4 230373577
noncomputable def c3044t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe0f0cc3e33f43f203f83fc3ff0c3c00c3c3033f00f1
noncomputable def c3044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3044t⟩
theorem c3044t_closed : every (GhostNGram.checkLocal c3044M c3044S 1) c3044t.values = true := by
  decide +kernel
noncomputable def c3044 : VerifiedNonhalting4 := ⟨c3044M,
  GhostNGram.check_neverHalts c3044M c3044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3044t_closed)⟩
noncomputable def c3045M : Machine 4 := unpackMachine4 422373577
noncomputable def c3045t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf83c30fc8cfd3ff4c3e0ff3cf0ffc033000c3c30fcc00f1
noncomputable def c3045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3045t⟩
theorem c3045t_closed : every (GhostNGram.checkLocal c3045M c3045S 1) c3045t.values = true := by
  decide +kernel
noncomputable def c3045 : VerifiedNonhalting4 := ⟨c3045M,
  GhostNGram.check_neverHalts c3045M c3045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3045t_closed)⟩
noncomputable def c3046M : Machine 4 := unpackMachine4 550373577
noncomputable def c3046t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33cf80c30fc8ffd0cc8c3e03c7ff00ff3f3000c3c30f3c0cfd
noncomputable def c3046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3046t⟩
theorem c3046t_closed : every (GhostNGram.checkLocal c3046M c3046S 1) c3046t.values = true := by
  decide +kernel
noncomputable def c3046 : VerifiedNonhalting4 := ⟨c3046M,
  GhostNGram.check_neverHalts c3046M c3046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3046t_closed)⟩
noncomputable def c3047M : Machine 4 := unpackMachine4 614373577
noncomputable def c3047t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3000c30330f8ffd0fc8f3e03c7ff00ff3f3000c3c30f3c0cfd
noncomputable def c3047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3047t⟩
theorem c3047t_closed : every (GhostNGram.checkLocal c3047M c3047S 1) c3047t.values = true := by
  decide +kernel
noncomputable def c3047 : VerifiedNonhalting4 := ⟨c3047M,
  GhostNGram.check_neverHalts c3047M c3047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3047t_closed)⟩
noncomputable def c3048M : Machine 4 := unpackMachine4 742373577
noncomputable def c3048t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fe0fcccfd0fc8c3e0ff0ffc00c3c3033f00f1
noncomputable def c3048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3048t⟩
theorem c3048t_closed : every (GhostNGram.checkLocal c3048M c3048S 1) c3048t.values = true := by
  decide +kernel
noncomputable def c3048 : VerifiedNonhalting4 := ⟨c3048M,
  GhostNGram.check_neverHalts c3048M c3048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3048t_closed)⟩
noncomputable def c3049M : Machine 4 := unpackMachine4 806373577
noncomputable def c3049t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33ff43f230f80f100c3c300ff0cfd
noncomputable def c3049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3049t⟩
theorem c3049t_closed : every (GhostNGram.checkLocal c3049M c3049S 1) c3049t.values = true := by
  decide +kernel
noncomputable def c3049 : VerifiedNonhalting4 := ⟨c3049M,
  GhostNGram.check_neverHalts c3049M c3049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3049t_closed)⟩
noncomputable def c3050M : Machine 4 := unpackMachine4 870373577
noncomputable def c3050t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0fccc3e33f43f233f83fcfff3c3c00c3c30f3f00f1
noncomputable def c3050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3050t⟩
theorem c3050t_closed : every (GhostNGram.checkLocal c3050M c3050S 1) c3050t.values = true := by
  decide +kernel
noncomputable def c3050 : VerifiedNonhalting4 := ⟨c3050M,
  GhostNGram.check_neverHalts c3050M c3050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3050t_closed)⟩
noncomputable def c3051M : Machine 4 := unpackMachine4 1062373577
noncomputable def c3051t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333f8ffe0fc83f133f4c3efff3cfc0ff03f000c3c30f0f00f1
noncomputable def c3051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3051t⟩
theorem c3051t_closed : every (GhostNGram.checkLocal c3051M c3051S 1) c3051t.values = true := by
  decide +kernel
noncomputable def c3051 : VerifiedNonhalting4 := ⟨c3051M,
  GhostNGram.check_neverHalts c3051M c3051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3051t_closed)⟩
noncomputable def c3052M : Machine 4 := unpackMachine4 1126373577
noncomputable def c3052t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83f330f8cfd0fc8cfe03c43fcfff3c3c00c3c30f3f03f1
noncomputable def c3052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3052t⟩
theorem c3052t_closed : every (GhostNGram.checkLocal c3052M c3052S 1) c3052t.values = true := by
  decide +kernel
noncomputable def c3052 : VerifiedNonhalting4 := ⟨c3052M,
  GhostNGram.check_neverHalts c3052M c3052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3052t_closed)⟩
noncomputable def c3053M : Machine 4 := unpackMachine4 1190373577
noncomputable def c3053t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3f230f80f100c3c300ff0cfd
noncomputable def c3053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3053t⟩
theorem c3053t_closed : every (GhostNGram.checkLocal c3053M c3053S 1) c3053t.values = true := by
  decide +kernel
noncomputable def c3053 : VerifiedNonhalting4 := ⟨c3053M,
  GhostNGram.check_neverHalts c3053M c3053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3053t_closed)⟩
noncomputable def c3054M : Machine 4 := unpackMachine4 1254373577
noncomputable def c3054t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3f230f80f100c3c300ff0cfd
noncomputable def c3054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3054t⟩
theorem c3054t_closed : every (GhostNGram.checkLocal c3054M c3054S 1) c3054t.values = true := by
  decide +kernel
noncomputable def c3054 : VerifiedNonhalting4 := ⟨c3054M,
  GhostNGram.check_neverHalts c3054M c3054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3054t_closed)⟩
noncomputable def c3055M : Machine 4 := unpackMachine4 99333597
noncomputable def c3055t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccfd30f83fc00c3c3003f00f1
noncomputable def c3055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3055t⟩
theorem c3055t_closed : every (GhostNGram.checkLocal c3055M c3055S 1) c3055t.values = true := by
  decide +kernel
noncomputable def c3055 : VerifiedNonhalting4 := ⟨c3055M,
  GhostNGram.check_neverHalts c3055M c3055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3055t_closed)⟩
noncomputable def c3056M : Machine 4 := unpackMachine4 9123333597
noncomputable def c3056tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc03c7cfcf0f3f3c0ff3cf00fc3f3000c3c3003c3ff0
noncomputable def c3056tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf33f8ffe0f0cffd30f8cfd0cf40fd0ff4f3e
noncomputable def c3056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3056tl c3056tr
noncomputable def c3056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3056t⟩
theorem c3056tl_closed : every (GhostNGram.checkLocal c3056M c3056S 1) c3056tl.values = true := by
  decide +kernel
theorem c3056tr_closed : every (GhostNGram.checkLocal c3056M c3056S 1) c3056tr.values = true := by
  decide +kernel
theorem c3056t_closed : every (GhostNGram.checkLocal c3056M c3056S 1) c3056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3056tl c3056tr (by decide +kernel) c3056tl_closed c3056tr_closed
noncomputable def c3056 : VerifiedNonhalting4 := ⟨c3056M,
  GhostNGram.check_neverHalts c3056M c3056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3056t_closed)⟩
noncomputable def c3057M : Machine 4 := unpackMachine4 10403333597
noncomputable def c3057tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7cfc0ff3ffc0fc0ff000c3c3033c3c3c
noncomputable def c3057tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cffe0f0cccf30f833e03f4cfd0ff4cfe
noncomputable def c3057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3057tl c3057tr
noncomputable def c3057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3057t⟩
theorem c3057tl_closed : every (GhostNGram.checkLocal c3057M c3057S 1) c3057tl.values = true := by
  decide +kernel
theorem c3057tr_closed : every (GhostNGram.checkLocal c3057M c3057S 1) c3057tr.values = true := by
  decide +kernel
theorem c3057t_closed : every (GhostNGram.checkLocal c3057M c3057S 1) c3057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3057tl c3057tr (by decide +kernel) c3057tl_closed c3057tr_closed
noncomputable def c3057 : VerifiedNonhalting4 := ⟨c3057M,
  GhostNGram.check_neverHalts c3057M c3057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3057t_closed)⟩
noncomputable def c3058M : Machine 4 := unpackMachine4 2851333597
noncomputable def c3058tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f100f7ffcf3f03fc03c43f03fc00f000c3c3033c3c3c
noncomputable def c3058tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f3c0cf3ff83c3333f3fd30f8cfd03f70fd0ff4cfe
noncomputable def c3058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c3058tl c3058tr
noncomputable def c3058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3058t⟩
theorem c3058tl_closed : every (GhostNGram.checkLocal c3058M c3058S 1) c3058tl.values = true := by
  decide +kernel
theorem c3058tr_closed : every (GhostNGram.checkLocal c3058M c3058S 1) c3058tr.values = true := by
  decide +kernel
theorem c3058t_closed : every (GhostNGram.checkLocal c3058M c3058S 1) c3058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c3058tl c3058tr (by decide +kernel) c3058tl_closed c3058tr_closed
noncomputable def c3058 : VerifiedNonhalting4 := ⟨c3058M,
  GhostNGram.check_neverHalts c3058M c3058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3058t_closed)⟩
noncomputable def c3059M : Machine 4 := unpackMachine4 4131333597
noncomputable def c3059tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fccff0cfc30f3c3cf3f33f03fc3c3000c0c300fc3ff0
noncomputable def c3059tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fd03f70fd33f73f13fc70f1fff00f10fc7ff1
noncomputable def c3059tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c3059tll c3059tlr
noncomputable def c3059trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff8ffe33fbcfe0ff8c3e03f803e3ff7ffdc0fb0fe
noncomputable def c3059trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3c0cfc33cfc30f0f3c3ff0cccf
noncomputable def c3059tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c3059trl c3059trr
noncomputable def c3059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c3059tl c3059tr
noncomputable def c3059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3059t⟩
theorem c3059tll_closed : every (GhostNGram.checkLocal c3059M c3059S 1) c3059tll.values = true := by
  decide +kernel
theorem c3059tlr_closed : every (GhostNGram.checkLocal c3059M c3059S 1) c3059tlr.values = true := by
  decide +kernel
theorem c3059tl_closed : every (GhostNGram.checkLocal c3059M c3059S 1) c3059tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c3059tll c3059tlr (by decide +kernel) c3059tll_closed c3059tlr_closed
theorem c3059trl_closed : every (GhostNGram.checkLocal c3059M c3059S 1) c3059trl.values = true := by
  decide +kernel
theorem c3059trr_closed : every (GhostNGram.checkLocal c3059M c3059S 1) c3059trr.values = true := by
  decide +kernel
theorem c3059tr_closed : every (GhostNGram.checkLocal c3059M c3059S 1) c3059tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c3059trl c3059trr (by decide +kernel) c3059trl_closed c3059trr_closed
theorem c3059t_closed : every (GhostNGram.checkLocal c3059M c3059S 1) c3059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c3059tl c3059tr (by decide +kernel) c3059tl_closed c3059tr_closed
noncomputable def c3059 : VerifiedNonhalting4 := ⟨c3059M,
  GhostNGram.check_neverHalts c3059M c3059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3059t_closed)⟩
noncomputable def c3060M : Machine 4 := unpackMachine4 15651333597
noncomputable def c3060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff3ff4c3e0f0c0f130f40fc00c3c300ff0cfd
noncomputable def c3060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3060t⟩
theorem c3060t_closed : every (GhostNGram.checkLocal c3060M c3060S 1) c3060t.values = true := by
  decide +kernel
noncomputable def c3060 : VerifiedNonhalting4 := ⟨c3060M,
  GhostNGram.check_neverHalts c3060M c3060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3060t_closed)⟩
noncomputable def c3061M : Machine 4 := unpackMachine4 16931333597
noncomputable def c3061tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd30fbffc03c4cfdf3f03fc00c3c30f0f0ffc
noncomputable def c3061tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fffff83c333fbcfe3ff80ff
noncomputable def c3061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3061tl c3061tr
noncomputable def c3061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3061t⟩
theorem c3061tl_closed : every (GhostNGram.checkLocal c3061M c3061S 1) c3061tl.values = true := by
  decide +kernel
theorem c3061tr_closed : every (GhostNGram.checkLocal c3061M c3061S 1) c3061tr.values = true := by
  decide +kernel
theorem c3061t_closed : every (GhostNGram.checkLocal c3061M c3061S 1) c3061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3061tl c3061tr (by decide +kernel) c3061tl_closed c3061tr_closed
noncomputable def c3061 : VerifiedNonhalting4 := ⟨c3061M,
  GhostNGram.check_neverHalts c3061M c3061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3061t_closed)⟩
noncomputable def c3062M : Machine 4 := unpackMachine4 419333597
noncomputable def c3062t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e0f0cffd03c4cfd30fbcf0ffc033000c3c30fcc03fc
noncomputable def c3062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3062t⟩
theorem c3062t_closed : every (GhostNGram.checkLocal c3062M c3062S 1) c3062t.values = true := by
  decide +kernel
noncomputable def c3062 : VerifiedNonhalting4 := ⟨c3062M,
  GhostNGram.check_neverHalts c3062M c3062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3062t_closed)⟩
noncomputable def c3063M : Machine 4 := unpackMachine4 484293597
noncomputable def c3063tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc433c0ff3cf000c3c30fcc3ff0
noncomputable def c3063tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf3e030cfc233f4ffd3308c3e
noncomputable def c3063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3063tl c3063tr
noncomputable def c3063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3063t⟩
theorem c3063tl_closed : every (GhostNGram.checkLocal c3063M c3063S 1) c3063tl.values = true := by
  decide +kernel
theorem c3063tr_closed : every (GhostNGram.checkLocal c3063M c3063S 1) c3063tr.values = true := by
  decide +kernel
theorem c3063t_closed : every (GhostNGram.checkLocal c3063M c3063S 1) c3063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3063tl c3063tr (by decide +kernel) c3063tl_closed c3063tr_closed
noncomputable def c3063 : VerifiedNonhalting4 := ⟨c3063M,
  GhostNGram.check_neverHalts c3063M c3063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3063t_closed)⟩
noncomputable def c3064M : Machine 4 := unpackMachine4 485893597
noncomputable def c3064t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccf23fc8c3e0cc40f100c3c300ff0cfd
noncomputable def c3064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3064t⟩
theorem c3064t_closed : every (GhostNGram.checkLocal c3064M c3064S 1) c3064t.values = true := by
  decide +kernel
noncomputable def c3064 : VerifiedNonhalting4 := ⟨c3064M,
  GhostNGram.check_neverHalts c3064M c3064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3064t_closed)⟩
noncomputable def c3065M : Machine 4 := unpackMachine4 547973597
noncomputable def c3065t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30c08c3e030c0f100c3c300ff0cfd
noncomputable def c3065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3065t⟩
theorem c3065t_closed : every (GhostNGram.checkLocal c3065M c3065S 1) c3065t.values = true := by
  decide +kernel
noncomputable def c3065 : VerifiedNonhalting4 := ⟨c3065M,
  GhostNGram.check_neverHalts c3065M c3065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3065t_closed)⟩
noncomputable def c3066M : Machine 4 := unpackMachine4 548293597
noncomputable def c3066t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e0f0c30233f4ffd30fbff00ff3f3000c3c30f3c00f1
noncomputable def c3066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3066t⟩
theorem c3066t_closed : every (GhostNGram.checkLocal c3066M c3066S 1) c3066t.values = true := by
  decide +kernel
noncomputable def c3066 : VerifiedNonhalting4 := ⟨c3066M,
  GhostNGram.check_neverHalts c3066M c3066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3066t_closed)⟩
noncomputable def c3067M : Machine 4 := unpackMachine4 548613597
noncomputable def c3067t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf83c30c08ffd0008c3e03c7ff00ff3f3000c3c30f3c0cfd
noncomputable def c3067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3067t⟩
theorem c3067t_closed : every (GhostNGram.checkLocal c3067M c3067S 1) c3067t.values = true := by
  decide +kernel
noncomputable def c3067 : VerifiedNonhalting4 := ⟨c3067M,
  GhostNGram.check_neverHalts c3067M c3067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3067t_closed)⟩
noncomputable def c3068M : Machine 4 := unpackMachine4 548773597
noncomputable def c3068t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33cf80030c08ffd0008c3e03c7ff00ff3f3000c3c30f3c0cfd
noncomputable def c3068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3068t⟩
theorem c3068t_closed : every (GhostNGram.checkLocal c3068M c3068S 1) c3068t.values = true := by
  decide +kernel
noncomputable def c3068 : VerifiedNonhalting4 := ⟨c3068M,
  GhostNGram.check_neverHalts c3068M c3068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3068t_closed)⟩
noncomputable def c3069M : Machine 4 := unpackMachine4 550053597
noncomputable def c3069t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e0f0c33233f4ffd30fbff00ff3f3000c3c30f3c00f1
noncomputable def c3069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3069t⟩
theorem c3069t_closed : every (GhostNGram.checkLocal c3069M c3069S 1) c3069t.values = true := by
  decide +kernel
noncomputable def c3069 : VerifiedNonhalting4 := ⟨c3069M,
  GhostNGram.check_neverHalts c3069M c3069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3069t_closed)⟩
noncomputable def c3070M : Machine 4 := unpackMachine4 550213597
noncomputable def c3070t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c330f8f3e03c8ffd0cc83f203c7ff00ff3f3000c3c30f3c0cfd
noncomputable def c3070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3070t⟩
theorem c3070t_closed : every (GhostNGram.checkLocal c3070M c3070S 1) c3070t.values = true := by
  decide +kernel
noncomputable def c3070 : VerifiedNonhalting4 := ⟨c3070M,
  GhostNGram.check_neverHalts c3070M c3070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3070t_closed)⟩
noncomputable def c3071M : Machine 4 := unpackMachine4 550373597
noncomputable def c3071t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c330f8ffd0cc8f3e03c7ff00ff3f3000c3c30f3c0cfd
noncomputable def c3071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3071t⟩
theorem c3071t_closed : every (GhostNGram.checkLocal c3071M c3071S 1) c3071t.values = true := by
  decide +kernel
noncomputable def c3071 : VerifiedNonhalting4 := ⟨c3071M,
  GhostNGram.check_neverHalts c3071M c3071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3071t_closed)⟩
noncomputable def c3072M : Machine 4 := unpackMachine4 611333597
noncomputable def c3072t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c3c33cf8ffd30f800303c7ff00ff3f3000c3c30f3c0cfd
noncomputable def c3072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3072t⟩
theorem c3072t_closed : every (GhostNGram.checkLocal c3072M c3072S 1) c3072t.values = true := by
  decide +kernel
noncomputable def c3072 : VerifiedNonhalting4 := ⟨c3072M,
  GhostNGram.check_neverHalts c3072M c3072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3072t_closed)⟩
noncomputable def c3073M : Machine 4 := unpackMachine4 803333597
noncomputable def c3073t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffd30f80f100c3c300ff0cfd
noncomputable def c3073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3073t⟩
theorem c3073t_closed : every (GhostNGram.checkLocal c3073M c3073S 1) c3073t.values = true := by
  decide +kernel
noncomputable def c3073 : VerifiedNonhalting4 := ⟨c3073M,
  GhostNGram.check_neverHalts c3073M c3073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3073t_closed)⟩
noncomputable def c3074M : Machine 4 := unpackMachine4 9827333597
noncomputable def c3074tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcfff3c3cfcf3cfc03c3cf000c3c30fcc3ff0
noncomputable def c3074tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3ccfe3ff83f33ff4c3e0fc433d33f4f3e
noncomputable def c3074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3074tl c3074tr
noncomputable def c3074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3074t⟩
theorem c3074tl_closed : every (GhostNGram.checkLocal c3074M c3074S 1) c3074tl.values = true := by
  decide +kernel
theorem c3074tr_closed : every (GhostNGram.checkLocal c3074M c3074S 1) c3074tr.values = true := by
  decide +kernel
theorem c3074t_closed : every (GhostNGram.checkLocal c3074M c3074S 1) c3074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3074tl c3074tr (by decide +kernel) c3074tl_closed c3074tr_closed
noncomputable def c3074 : VerifiedNonhalting4 := ⟨c3074M,
  GhostNGram.check_neverHalts c3074M c3074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3074t_closed)⟩
noncomputable def c3075M : Machine 4 := unpackMachine4 11107333597
noncomputable def c3075tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7cfc0ff3ffc0fc0ff000c3c3033c3c3c
noncomputable def c3075tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf3ff83f3333c33e33f43fd30f8cfe
noncomputable def c3075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3075tl c3075tr
noncomputable def c3075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3075t⟩
theorem c3075tl_closed : every (GhostNGram.checkLocal c3075M c3075S 1) c3075tl.values = true := by
  decide +kernel
theorem c3075tr_closed : every (GhostNGram.checkLocal c3075M c3075S 1) c3075tr.values = true := by
  decide +kernel
theorem c3075t_closed : every (GhostNGram.checkLocal c3075M c3075S 1) c3075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3075tl c3075tr (by decide +kernel) c3075tl_closed c3075tr_closed
noncomputable def c3075 : VerifiedNonhalting4 := ⟨c3075M,
  GhostNGram.check_neverHalts c3075M c3075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3075t_closed)⟩
noncomputable def c3076M : Machine 4 := unpackMachine4 3491333597
noncomputable def c3076tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc7cfc0ff3ffc0fc0ff000c3c3033c3c3c
noncomputable def c3076tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cffe0fccccfcff4c3ec3f4cfd0ff4cfe
noncomputable def c3076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c3076tl c3076tr
noncomputable def c3076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3076t⟩
theorem c3076tl_closed : every (GhostNGram.checkLocal c3076M c3076S 1) c3076tl.values = true := by
  decide +kernel
theorem c3076tr_closed : every (GhostNGram.checkLocal c3076M c3076S 1) c3076tr.values = true := by
  decide +kernel
theorem c3076t_closed : every (GhostNGram.checkLocal c3076M c3076S 1) c3076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c3076tl c3076tr (by decide +kernel) c3076tl_closed c3076tr_closed
noncomputable def c3076 : VerifiedNonhalting4 := ⟨c3076M,
  GhostNGram.check_neverHalts c3076M c3076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3076t_closed)⟩
noncomputable def c3077M : Machine 4 := unpackMachine4 4771333597
noncomputable def c3077tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fccff0cfc30f3c3cf3f33f03fc3c3000c0c300fc3ff0
noncomputable def c3077tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fd03f70fd33f73f13fc70f1fff00f10fc7ff1
noncomputable def c3077tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c3077tll c3077tlr
noncomputable def c3077trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff8ffe33fbcfe0ff8c3e03f803e3ff7ffdc0fb0fe
noncomputable def c3077trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3c0cfc33cff30fcf3f3ffccccf
noncomputable def c3077tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c3077trl c3077trr
noncomputable def c3077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c3077tl c3077tr
noncomputable def c3077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3077t⟩
theorem c3077tll_closed : every (GhostNGram.checkLocal c3077M c3077S 1) c3077tll.values = true := by
  decide +kernel
theorem c3077tlr_closed : every (GhostNGram.checkLocal c3077M c3077S 1) c3077tlr.values = true := by
  decide +kernel
theorem c3077tl_closed : every (GhostNGram.checkLocal c3077M c3077S 1) c3077tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c3077tll c3077tlr (by decide +kernel) c3077tll_closed c3077tlr_closed
theorem c3077trl_closed : every (GhostNGram.checkLocal c3077M c3077S 1) c3077trl.values = true := by
  decide +kernel
theorem c3077trr_closed : every (GhostNGram.checkLocal c3077M c3077S 1) c3077trr.values = true := by
  decide +kernel
theorem c3077tr_closed : every (GhostNGram.checkLocal c3077M c3077S 1) c3077tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c3077trl c3077trr (by decide +kernel) c3077trl_closed c3077trr_closed
theorem c3077t_closed : every (GhostNGram.checkLocal c3077M c3077S 1) c3077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c3077tl c3077tr (by decide +kernel) c3077tl_closed c3077tr_closed
noncomputable def c3077 : VerifiedNonhalting4 := ⟨c3077M,
  GhostNGram.check_neverHalts c3077M c3077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3077t_closed)⟩
noncomputable def c3078M : Machine 4 := unpackMachine4 9891333597
noncomputable def c3078tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcfff3c3cfcf3cfc03c3cf000c3c30fcc3ff0
noncomputable def c3078tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3ccfe3ff83f33ff4c3e0fc433d33f4f3e
noncomputable def c3078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3078tl c3078tr
noncomputable def c3078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3078t⟩
theorem c3078tl_closed : every (GhostNGram.checkLocal c3078M c3078S 1) c3078tl.values = true := by
  decide +kernel
theorem c3078tr_closed : every (GhostNGram.checkLocal c3078M c3078S 1) c3078tr.values = true := by
  decide +kernel
theorem c3078t_closed : every (GhostNGram.checkLocal c3078M c3078S 1) c3078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3078tl c3078tr (by decide +kernel) c3078tl_closed c3078tr_closed
noncomputable def c3078 : VerifiedNonhalting4 := ⟨c3078M,
  GhostNGram.check_neverHalts c3078M c3078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3078t_closed)⟩
noncomputable def c3079M : Machine 4 := unpackMachine4 11171333597
noncomputable def c3079tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7cfc0ff3ffc0fc0ff000c3c3033c3c3c
noncomputable def c3079tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf3ff83f3333c33e33f43fd30f8cfe
noncomputable def c3079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3079tl c3079tr
noncomputable def c3079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3079t⟩
theorem c3079tl_closed : every (GhostNGram.checkLocal c3079M c3079S 1) c3079tl.values = true := by
  decide +kernel
theorem c3079tr_closed : every (GhostNGram.checkLocal c3079M c3079S 1) c3079tr.values = true := by
  decide +kernel
theorem c3079t_closed : every (GhostNGram.checkLocal c3079M c3079S 1) c3079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3079tl c3079tr (by decide +kernel) c3079tl_closed c3079tr_closed
noncomputable def c3079 : VerifiedNonhalting4 := ⟨c3079M,
  GhostNGram.check_neverHalts c3079M c3079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3079t_closed)⟩
noncomputable def c3080M : Machine 4 := unpackMachine4 16291333597
noncomputable def c3080t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcc3e3ff7ffd0fcccfd03c7c3d0ff0030f0c0cfc3ff3cfd
noncomputable def c3080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3080t⟩
theorem c3080t_closed : every (GhostNGram.checkLocal c3080M c3080S 1) c3080t.values = true := by
  decide +kernel
noncomputable def c3080 : VerifiedNonhalting4 := ⟨c3080M,
  GhostNGram.check_neverHalts c3080M c3080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3080t_closed)⟩
noncomputable def c3081M : Machine 4 := unpackMachine4 17571333597
noncomputable def c3081tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd30fbffc03c4cfdf3f03fc00c3c30f0f0ffc
noncomputable def c3081tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffff83f333fbcfe3ff8cff
noncomputable def c3081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3081tl c3081tr
noncomputable def c3081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3081t⟩
theorem c3081tl_closed : every (GhostNGram.checkLocal c3081M c3081S 1) c3081tl.values = true := by
  decide +kernel
theorem c3081tr_closed : every (GhostNGram.checkLocal c3081M c3081S 1) c3081tr.values = true := by
  decide +kernel
theorem c3081t_closed : every (GhostNGram.checkLocal c3081M c3081S 1) c3081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3081tl c3081tr (by decide +kernel) c3081tl_closed c3081tr_closed
noncomputable def c3081 : VerifiedNonhalting4 := ⟨c3081M,
  GhostNGram.check_neverHalts c3081M c3081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3081t_closed)⟩
noncomputable def c3082M : Machine 4 := unpackMachine4 10019333597
noncomputable def c3082tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff3ffcf0f3f3cf3f3cf00fc3f3000c3c3003c3ff0
noncomputable def c3082tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3ccfe3ff83f33ff4c3e0fc433d33f4f3e
noncomputable def c3082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3082tl c3082tr
noncomputable def c3082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3082t⟩
theorem c3082tl_closed : every (GhostNGram.checkLocal c3082M c3082S 1) c3082tl.values = true := by
  decide +kernel
theorem c3082tr_closed : every (GhostNGram.checkLocal c3082M c3082S 1) c3082tr.values = true := by
  decide +kernel
theorem c3082t_closed : every (GhostNGram.checkLocal c3082M c3082S 1) c3082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3082tl c3082tr (by decide +kernel) c3082tl_closed c3082tr_closed
noncomputable def c3082 : VerifiedNonhalting4 := ⟨c3082M,
  GhostNGram.check_neverHalts c3082M c3082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3082t_closed)⟩
noncomputable def c3083M : Machine 4 := unpackMachine4 11299333597
noncomputable def c3083tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7cfc0ff3ffc0fc0ff000c3c3033c3c3c
noncomputable def c3083tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf3ff83f3333c33e33f43fd30f8cfe
noncomputable def c3083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3083tl c3083tr
noncomputable def c3083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3083t⟩
theorem c3083tl_closed : every (GhostNGram.checkLocal c3083M c3083S 1) c3083tl.values = true := by
  decide +kernel
theorem c3083tr_closed : every (GhostNGram.checkLocal c3083M c3083S 1) c3083tr.values = true := by
  decide +kernel
theorem c3083t_closed : every (GhostNGram.checkLocal c3083M c3083S 1) c3083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3083tl c3083tr (by decide +kernel) c3083tl_closed c3083tr_closed
noncomputable def c3083 : VerifiedNonhalting4 := ⟨c3083M,
  GhostNGram.check_neverHalts c3083M c3083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3083t_closed)⟩
noncomputable def c3084M : Machine 4 := unpackMachine4 10083333597
noncomputable def c3084tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcfff3c3cfcf3cfc03c3cf000c3c30fcc3ff0
noncomputable def c3084tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3ccfe3ff83f33ff4c3e0fc433d33f4f3e
noncomputable def c3084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3084tl c3084tr
noncomputable def c3084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3084t⟩
theorem c3084tl_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084tl.values = true := by
  decide +kernel
theorem c3084tr_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084tr.values = true := by
  decide +kernel
theorem c3084t_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3084tl c3084tr (by decide +kernel) c3084tl_closed c3084tr_closed
noncomputable def c3084 : VerifiedNonhalting4 := ⟨c3084M,
  GhostNGram.check_neverHalts c3084M c3084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3084t_closed)⟩
noncomputable def c3085M : Machine 4 := unpackMachine4 11363333597
noncomputable def c3085tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7cfc0ff3ffc0fc0ff000c3c3033c3c3c
noncomputable def c3085tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf3ff83f3333c33e33f43fd30f8cfe
noncomputable def c3085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3085tl c3085tr
noncomputable def c3085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3085t⟩
theorem c3085tl_closed : every (GhostNGram.checkLocal c3085M c3085S 1) c3085tl.values = true := by
  decide +kernel
theorem c3085tr_closed : every (GhostNGram.checkLocal c3085M c3085S 1) c3085tr.values = true := by
  decide +kernel
theorem c3085t_closed : every (GhostNGram.checkLocal c3085M c3085S 1) c3085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3085tl c3085tr (by decide +kernel) c3085tl_closed c3085tr_closed
noncomputable def c3085 : VerifiedNonhalting4 := ⟨c3085M,
  GhostNGram.check_neverHalts c3085M c3085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3085t_closed)⟩
noncomputable def c3086M : Machine 4 := unpackMachine4 1187493597
noncomputable def c3086t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333f43c230f83fc00c3c3003f00f1
noncomputable def c3086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3086t⟩
theorem c3086t_closed : every (GhostNGram.checkLocal c3086M c3086S 1) c3086t.values = true := by
  decide +kernel
noncomputable def c3086 : VerifiedNonhalting4 := ⟨c3086M,
  GhostNGram.check_neverHalts c3086M c3086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3086t_closed)⟩
noncomputable def c3087M : Machine 4 := unpackMachine4 1188293597
noncomputable def c3087t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf83f30f08cfd3ff4c3e0ff3cf0ffc033000c3c30fcc00f1
noncomputable def c3087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3087t⟩
theorem c3087t_closed : every (GhostNGram.checkLocal c3087M c3087S 1) c3087t.values = true := by
  decide +kernel
noncomputable def c3087 : VerifiedNonhalting4 := ⟨c3087M,
  GhostNGram.check_neverHalts c3087M c3087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3087t_closed)⟩
noncomputable def c3088M : Machine 4 := unpackMachine4 1188613597
noncomputable def c3088t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f330f8f3e0c08ffd00083c203c7ff00ff3f3000c3c30f3c0cfd
noncomputable def c3088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3088t⟩
theorem c3088t_closed : every (GhostNGram.checkLocal c3088M c3088S 1) c3088t.values = true := by
  decide +kernel
noncomputable def c3088 : VerifiedNonhalting4 := ⟨c3088M,
  GhostNGram.check_neverHalts c3088M c3088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3088t_closed)⟩
noncomputable def c3089M : Machine 4 := unpackMachine4 1188773597
noncomputable def c3089t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33cf83330f08ffd0308c3e03c7ff00ff3f3000c3c30f3c0cfd
noncomputable def c3089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3089t⟩
theorem c3089t_closed : every (GhostNGram.checkLocal c3089M c3089S 1) c3089t.values = true := by
  decide +kernel
noncomputable def c3089 : VerifiedNonhalting4 := ⟨c3089M,
  GhostNGram.check_neverHalts c3089M c3089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3089t_closed)⟩
noncomputable def c3090M : Machine 4 := unpackMachine4 1189253597
noncomputable def c3090t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33ff43f230f80f100c3c300ff0cfd
noncomputable def c3090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3090t⟩
theorem c3090t_closed : every (GhostNGram.checkLocal c3090M c3090S 1) c3090t.values = true := by
  decide +kernel
noncomputable def c3090 : VerifiedNonhalting4 := ⟨c3090M,
  GhostNGram.check_neverHalts c3090M c3090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3090t_closed)⟩
noncomputable def c3091M : Machine 4 := unpackMachine4 1190213597
noncomputable def c3091t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3f230f80f100c3c300ff0cfd
noncomputable def c3091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3091t⟩
theorem c3091t_closed : every (GhostNGram.checkLocal c3091M c3091S 1) c3091t.values = true := by
  decide +kernel
noncomputable def c3091 : VerifiedNonhalting4 := ⟨c3091M,
  GhostNGram.check_neverHalts c3091M c3091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3091t_closed)⟩
noncomputable def c3092M : Machine 4 := unpackMachine4 1190373597
noncomputable def c3092t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3f230f80f100c3c300ff0cfd
noncomputable def c3092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3092t⟩
theorem c3092t_closed : every (GhostNGram.checkLocal c3092M c3092S 1) c3092t.values = true := by
  decide +kernel
noncomputable def c3092 : VerifiedNonhalting4 := ⟨c3092M,
  GhostNGram.check_neverHalts c3092M c3092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3092t_closed)⟩
noncomputable def c3093M : Machine 4 := unpackMachine4 1251333597
noncomputable def c3093t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f333f4c3e0ff0030f0c00f1
noncomputable def c3093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3093t⟩
theorem c3093t_closed : every (GhostNGram.checkLocal c3093M c3093S 1) c3093t.values = true := by
  decide +kernel
noncomputable def c3093 : VerifiedNonhalting4 := ⟨c3093M,
  GhostNGram.check_neverHalts c3093M c3093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3093t_closed)⟩
noncomputable def c3094M : Machine 4 := unpackMachine4 35341257
noncomputable def c3094tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3ab4a0400036ad2810166dab5d526b9b6ad7540000000ca066b9800375401663ab5d526b980001800000000060005480001800166000dd526b98ead754
noncomputable def c3094tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x173700758b52cdd56d62d4059d5b56ad9ae756d5ab4b3700758b5000a000ea9405980756ad5cdc0000e340000075695000156d5a566b980756ad
noncomputable def c3094tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 770678195085) c3094tll c3094tlr
noncomputable def c3094trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb358eadacd5cd63ab6b34b358003acd5cd6000eb340028eadacd9ae63ac56e4059b6b15b90166001d6e66b980075b901663ac56e66b9b6b15b9
noncomputable def c3094trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb35d5b59c65cd756d6718002d5b59b62cd601d671973580759c62cd60002679735800099e2cd6dab6b35735b6adacd000a000123800280759b6
noncomputable def c3094tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728423117) c3094trl c3094trr
noncomputable def c3094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1595401787573) c3094tl c3094tr
noncomputable def c3094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2ada80756d5a3ab40018000), (unpackWindows 6 3 5 0x26b980b35cd659ac0028000), c3094t⟩
theorem c3094tll_closed : every (GhostNGram.checkLocal c3094M c3094S 2) c3094tll.values = true := by
  decide +kernel
theorem c3094tlr_closed : every (GhostNGram.checkLocal c3094M c3094S 2) c3094tlr.values = true := by
  decide +kernel
theorem c3094tl_closed : every (GhostNGram.checkLocal c3094M c3094S 2) c3094tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 770678195085) c3094tll c3094tlr (by decide +kernel) c3094tll_closed c3094tlr_closed
theorem c3094trl_closed : every (GhostNGram.checkLocal c3094M c3094S 2) c3094trl.values = true := by
  decide +kernel
theorem c3094trr_closed : every (GhostNGram.checkLocal c3094M c3094S 2) c3094trr.values = true := by
  decide +kernel
theorem c3094tr_closed : every (GhostNGram.checkLocal c3094M c3094S 2) c3094tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728423117) c3094trl c3094trr (by decide +kernel) c3094trl_closed c3094trr_closed
theorem c3094t_closed : every (GhostNGram.checkLocal c3094M c3094S 2) c3094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1595401787573) c3094tl c3094tr (by decide +kernel) c3094tl_closed c3094tr_closed
noncomputable def c3094 : VerifiedNonhalting4 := ⟨c3094M,
  GhostNGram.check_neverHalts c3094M c3094S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3094t_closed)⟩
noncomputable def c3095M : Machine 4 := unpackMachine4 99981277
noncomputable def c3095tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f4ff1ffc43f103c70f1cfc4fcc3333ccc303003030c3c30f033fcc
noncomputable def c3095tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcffefffbcfec3f8cfecffb03efff7002cff4cfdf3f43fd3ff4c3e
noncomputable def c3095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3095tl c3095tr
noncomputable def c3095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3095t⟩
theorem c3095tl_closed : every (GhostNGram.checkLocal c3095M c3095S 1) c3095tl.values = true := by
  decide +kernel
theorem c3095tr_closed : every (GhostNGram.checkLocal c3095M c3095S 1) c3095tr.values = true := by
  decide +kernel
theorem c3095t_closed : every (GhostNGram.checkLocal c3095M c3095S 1) c3095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3095tl c3095tr (by decide +kernel) c3095tl_closed c3095tr_closed
noncomputable def c3095 : VerifiedNonhalting4 := ⟨c3095M,
  GhostNGram.check_neverHalts c3095M c3095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3095t_closed)⟩
noncomputable def c3096M : Machine 4 := unpackMachine4 163981277
noncomputable def c3096tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc3333ccc3f30c0c00c0c30f0c3c0c
noncomputable def c3096tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f7ff103f73f103c70f10fc4ff1
noncomputable def c3096tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c3096tll c3096tlr
noncomputable def c3096trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fb0023008ffdf3f43fdcff7ffd
noncomputable def c3096trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fffe000f3fec3f8cfef3f8ffe
noncomputable def c3096tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3096trl c3096trr
noncomputable def c3096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3096tl c3096tr
noncomputable def c3096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3096t⟩
theorem c3096tll_closed : every (GhostNGram.checkLocal c3096M c3096S 1) c3096tll.values = true := by
  decide +kernel
theorem c3096tlr_closed : every (GhostNGram.checkLocal c3096M c3096S 1) c3096tlr.values = true := by
  decide +kernel
theorem c3096tl_closed : every (GhostNGram.checkLocal c3096M c3096S 1) c3096tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c3096tll c3096tlr (by decide +kernel) c3096tll_closed c3096tlr_closed
theorem c3096trl_closed : every (GhostNGram.checkLocal c3096M c3096S 1) c3096trl.values = true := by
  decide +kernel
theorem c3096trr_closed : every (GhostNGram.checkLocal c3096M c3096S 1) c3096trr.values = true := by
  decide +kernel
theorem c3096tr_closed : every (GhostNGram.checkLocal c3096M c3096S 1) c3096tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3096trl c3096trr (by decide +kernel) c3096trl_closed c3096trr_closed
theorem c3096t_closed : every (GhostNGram.checkLocal c3096M c3096S 1) c3096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3096tl c3096tr (by decide +kernel) c3096tl_closed c3096tr_closed
noncomputable def c3096 : VerifiedNonhalting4 := ⟨c3096M,
  GhostNGram.check_neverHalts c3096M c3096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3096t_closed)⟩
noncomputable def c3097M : Machine 4 := unpackMachine4 227981277
noncomputable def c3097tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f30cccf330c0c00c0c30f0c3c0c
noncomputable def c3097tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f7ff103f73f103c70f10fc4ff1
noncomputable def c3097tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c3097tll c3097tlr
noncomputable def c3097tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcffefffbcfec3f8cfecffb03e000b0023ff7cfd0ff73fdfff4c3e
noncomputable def c3097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3097tl c3097tr
noncomputable def c3097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3097t⟩
theorem c3097tll_closed : every (GhostNGram.checkLocal c3097M c3097S 1) c3097tll.values = true := by
  decide +kernel
theorem c3097tlr_closed : every (GhostNGram.checkLocal c3097M c3097S 1) c3097tlr.values = true := by
  decide +kernel
theorem c3097tl_closed : every (GhostNGram.checkLocal c3097M c3097S 1) c3097tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c3097tll c3097tlr (by decide +kernel) c3097tll_closed c3097tlr_closed
theorem c3097tr_closed : every (GhostNGram.checkLocal c3097M c3097S 1) c3097tr.values = true := by
  decide +kernel
theorem c3097t_closed : every (GhostNGram.checkLocal c3097M c3097S 1) c3097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3097tl c3097tr (by decide +kernel) c3097tl_closed c3097tr_closed
noncomputable def c3097 : VerifiedNonhalting4 := ⟨c3097M,
  GhostNGram.check_neverHalts c3097M c3097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3097t_closed)⟩
noncomputable def c3098M : Machine 4 := unpackMachine4 291981277
noncomputable def c3098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f4ff1ffc43f103c70f1cfc4fcc3333ccc303003030c3c30f033fcc
noncomputable def c3098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcffefffbcfec3f8cfecffb03efff7002cff4cfdf3f43fd3ff4c3e
noncomputable def c3098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3098tl c3098tr
noncomputable def c3098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3098t⟩
theorem c3098tl_closed : every (GhostNGram.checkLocal c3098M c3098S 1) c3098tl.values = true := by
  decide +kernel
theorem c3098tr_closed : every (GhostNGram.checkLocal c3098M c3098S 1) c3098tr.values = true := by
  decide +kernel
theorem c3098t_closed : every (GhostNGram.checkLocal c3098M c3098S 1) c3098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3098tl c3098tr (by decide +kernel) c3098tl_closed c3098tr_closed
noncomputable def c3098 : VerifiedNonhalting4 := ⟨c3098M,
  GhostNGram.check_neverHalts c3098M c3098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3098t_closed)⟩
noncomputable def c3099M : Machine 4 := unpackMachine4 419981277
noncomputable def c3099tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfccf030cccf333c3000c303030c0c0c
noncomputable def c3099tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc7cf103c70f133c43f1
noncomputable def c3099tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c3099tll c3099tlr
noncomputable def c3099trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e3ff7ffdc0083fdc3f4cfdf3f73fd
noncomputable def c3099trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffefffbcfef0fb0fe33fb3fe
noncomputable def c3099tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3099trl c3099trr
noncomputable def c3099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3099tl c3099tr
noncomputable def c3099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3099t⟩
theorem c3099tll_closed : every (GhostNGram.checkLocal c3099M c3099S 1) c3099tll.values = true := by
  decide +kernel
theorem c3099tlr_closed : every (GhostNGram.checkLocal c3099M c3099S 1) c3099tlr.values = true := by
  decide +kernel
theorem c3099tl_closed : every (GhostNGram.checkLocal c3099M c3099S 1) c3099tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c3099tll c3099tlr (by decide +kernel) c3099tll_closed c3099tlr_closed
theorem c3099trl_closed : every (GhostNGram.checkLocal c3099M c3099S 1) c3099trl.values = true := by
  decide +kernel
theorem c3099trr_closed : every (GhostNGram.checkLocal c3099M c3099S 1) c3099trr.values = true := by
  decide +kernel
theorem c3099tr_closed : every (GhostNGram.checkLocal c3099M c3099S 1) c3099tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3099trl c3099trr (by decide +kernel) c3099trl_closed c3099trr_closed
theorem c3099t_closed : every (GhostNGram.checkLocal c3099M c3099S 1) c3099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3099tl c3099tr (by decide +kernel) c3099tl_closed c3099tr_closed
noncomputable def c3099 : VerifiedNonhalting4 := ⟨c3099M,
  GhostNGram.check_neverHalts c3099M c3099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3099t_closed)⟩
noncomputable def c3100M : Machine 4 := unpackMachine4 483981277
noncomputable def c3100tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7ccc3f33fcc3033c0c00c0c30f0c0ccc
noncomputable def c3100tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdcfc4ff1ffc70f130c7c3103c43f1
noncomputable def c3100tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c3100tll c3100tlr
noncomputable def c3100trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02fff7002300b3fd33f7cfd0ff4ffd
noncomputable def c3100trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30033ffbffe000fcfe30fb0fe33fb3fe
noncomputable def c3100tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c3100trl c3100trr
noncomputable def c3100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3100tl c3100tr
noncomputable def c3100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3100t⟩
theorem c3100tll_closed : every (GhostNGram.checkLocal c3100M c3100S 1) c3100tll.values = true := by
  decide +kernel
theorem c3100tlr_closed : every (GhostNGram.checkLocal c3100M c3100S 1) c3100tlr.values = true := by
  decide +kernel
theorem c3100tl_closed : every (GhostNGram.checkLocal c3100M c3100S 1) c3100tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c3100tll c3100tlr (by decide +kernel) c3100tll_closed c3100tlr_closed
theorem c3100trl_closed : every (GhostNGram.checkLocal c3100M c3100S 1) c3100trl.values = true := by
  decide +kernel
theorem c3100trr_closed : every (GhostNGram.checkLocal c3100M c3100S 1) c3100trr.values = true := by
  decide +kernel
theorem c3100tr_closed : every (GhostNGram.checkLocal c3100M c3100S 1) c3100tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c3100trl c3100trr (by decide +kernel) c3100trl_closed c3100trr_closed
theorem c3100t_closed : every (GhostNGram.checkLocal c3100M c3100S 1) c3100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3100tl c3100tr (by decide +kernel) c3100tl_closed c3100tr_closed
noncomputable def c3100 : VerifiedNonhalting4 := ⟨c3100M,
  GhostNGram.check_neverHalts c3100M c3100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3100t_closed)⟩
noncomputable def c3101M : Machine 4 := unpackMachine4 547981277
noncomputable def c3101tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f30cccf330c0c00c0c30f0c3c0c
noncomputable def c3101tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f7ff103f73f103c70f10fc4ff1
noncomputable def c3101tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c3101tll c3101tlr
noncomputable def c3101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcffefffbcfec3f8cfecffb03e000b0023ff7cfd0ff73fdfff4c3e
noncomputable def c3101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3101tl c3101tr
noncomputable def c3101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3101t⟩
theorem c3101tll_closed : every (GhostNGram.checkLocal c3101M c3101S 1) c3101tll.values = true := by
  decide +kernel
theorem c3101tlr_closed : every (GhostNGram.checkLocal c3101M c3101S 1) c3101tlr.values = true := by
  decide +kernel
theorem c3101tl_closed : every (GhostNGram.checkLocal c3101M c3101S 1) c3101tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c3101tll c3101tlr (by decide +kernel) c3101tll_closed c3101tlr_closed
theorem c3101tr_closed : every (GhostNGram.checkLocal c3101M c3101S 1) c3101tr.values = true := by
  decide +kernel
theorem c3101t_closed : every (GhostNGram.checkLocal c3101M c3101S 1) c3101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3101tl c3101tr (by decide +kernel) c3101tl_closed c3101tr_closed
noncomputable def c3101 : VerifiedNonhalting4 := ⟨c3101M,
  GhostNGram.check_neverHalts c3101M c3101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3101t_closed)⟩
noncomputable def c3102M : Machine 4 := unpackMachine4 739981277
noncomputable def c3102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f4ff1ffc43f103c70f1cfc4fcc3333ccc303003030c3c30f033fcc
noncomputable def c3102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccffefffbcfec3f8cfecffb03efff7002cff4cfdf3f43fd3ff4c3e
noncomputable def c3102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3102tl c3102tr
noncomputable def c3102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3102t⟩
theorem c3102tl_closed : every (GhostNGram.checkLocal c3102M c3102S 1) c3102tl.values = true := by
  decide +kernel
theorem c3102tr_closed : every (GhostNGram.checkLocal c3102M c3102S 1) c3102tr.values = true := by
  decide +kernel
theorem c3102t_closed : every (GhostNGram.checkLocal c3102M c3102S 1) c3102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3102tl c3102tr (by decide +kernel) c3102tl_closed c3102tr_closed
noncomputable def c3102 : VerifiedNonhalting4 := ⟨c3102M,
  GhostNGram.check_neverHalts c3102M c3102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3102t_closed)⟩
noncomputable def c3103M : Machine 4 := unpackMachine4 803981277
noncomputable def c3103tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc3333ccc3f30c0c00c0c30f0c3c0c
noncomputable def c3103tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f7ff103f73f103c70f10fc4ff1
noncomputable def c3103tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c3103tll c3103tlr
noncomputable def c3103trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fb002f008ffdf3f43fdcff7ffd
noncomputable def c3103trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfffe00cf3fec3f8cfef3f8ffe
noncomputable def c3103tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3103trl c3103trr
noncomputable def c3103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3103tl c3103tr
noncomputable def c3103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3103t⟩
theorem c3103tll_closed : every (GhostNGram.checkLocal c3103M c3103S 1) c3103tll.values = true := by
  decide +kernel
theorem c3103tlr_closed : every (GhostNGram.checkLocal c3103M c3103S 1) c3103tlr.values = true := by
  decide +kernel
theorem c3103tl_closed : every (GhostNGram.checkLocal c3103M c3103S 1) c3103tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c3103tll c3103tlr (by decide +kernel) c3103tll_closed c3103tlr_closed
theorem c3103trl_closed : every (GhostNGram.checkLocal c3103M c3103S 1) c3103trl.values = true := by
  decide +kernel
theorem c3103trr_closed : every (GhostNGram.checkLocal c3103M c3103S 1) c3103trr.values = true := by
  decide +kernel
theorem c3103tr_closed : every (GhostNGram.checkLocal c3103M c3103S 1) c3103tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3103trl c3103trr (by decide +kernel) c3103trl_closed c3103trr_closed
theorem c3103t_closed : every (GhostNGram.checkLocal c3103M c3103S 1) c3103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3103tl c3103tr (by decide +kernel) c3103tl_closed c3103tr_closed
noncomputable def c3103 : VerifiedNonhalting4 := ⟨c3103M,
  GhostNGram.check_neverHalts c3103M c3103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3103t_closed)⟩
noncomputable def c3104M : Machine 4 := unpackMachine4 867981277
noncomputable def c3104tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f30cccf330c0c00c0c30f0c3c0c
noncomputable def c3104tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f7ff103f73f103c70f10fc4ff1
noncomputable def c3104tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c3104tll c3104tlr
noncomputable def c3104trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fb0023008ffdf3f43fdcff7ffd
noncomputable def c3104trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfffe00cf3fec3f8cfef3f8ffe
noncomputable def c3104tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3104trl c3104trr
noncomputable def c3104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3104tl c3104tr
noncomputable def c3104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3104t⟩
theorem c3104tll_closed : every (GhostNGram.checkLocal c3104M c3104S 1) c3104tll.values = true := by
  decide +kernel
theorem c3104tlr_closed : every (GhostNGram.checkLocal c3104M c3104S 1) c3104tlr.values = true := by
  decide +kernel
theorem c3104tl_closed : every (GhostNGram.checkLocal c3104M c3104S 1) c3104tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c3104tll c3104tlr (by decide +kernel) c3104tll_closed c3104tlr_closed
theorem c3104trl_closed : every (GhostNGram.checkLocal c3104M c3104S 1) c3104trl.values = true := by
  decide +kernel
theorem c3104trr_closed : every (GhostNGram.checkLocal c3104M c3104S 1) c3104trr.values = true := by
  decide +kernel
theorem c3104tr_closed : every (GhostNGram.checkLocal c3104M c3104S 1) c3104tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3104trl c3104trr (by decide +kernel) c3104trl_closed c3104trr_closed
theorem c3104t_closed : every (GhostNGram.checkLocal c3104M c3104S 1) c3104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3104tl c3104tr (by decide +kernel) c3104tl_closed c3104tr_closed
noncomputable def c3104 : VerifiedNonhalting4 := ⟨c3104M,
  GhostNGram.check_neverHalts c3104M c3104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3104t_closed)⟩
noncomputable def c3105M : Machine 4 := unpackMachine4 931981277
noncomputable def c3105tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f30cccf330c0c00c0c30f0c3c0c
noncomputable def c3105tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f7ff103f73f103c70f10fc4ff1
noncomputable def c3105tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c3105tll c3105tlr
noncomputable def c3105trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fb002c0f8ffdf3f43fdcff7ffd
noncomputable def c3105trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc03330ccffe33fbcfecffbffe
noncomputable def c3105tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c3105trl c3105trr
noncomputable def c3105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3105tl c3105tr
noncomputable def c3105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3105t⟩
theorem c3105tll_closed : every (GhostNGram.checkLocal c3105M c3105S 1) c3105tll.values = true := by
  decide +kernel
theorem c3105tlr_closed : every (GhostNGram.checkLocal c3105M c3105S 1) c3105tlr.values = true := by
  decide +kernel
theorem c3105tl_closed : every (GhostNGram.checkLocal c3105M c3105S 1) c3105tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c3105tll c3105tlr (by decide +kernel) c3105tll_closed c3105tlr_closed
theorem c3105trl_closed : every (GhostNGram.checkLocal c3105M c3105S 1) c3105trl.values = true := by
  decide +kernel
theorem c3105trr_closed : every (GhostNGram.checkLocal c3105M c3105S 1) c3105trr.values = true := by
  decide +kernel
theorem c3105tr_closed : every (GhostNGram.checkLocal c3105M c3105S 1) c3105tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c3105trl c3105trr (by decide +kernel) c3105trl_closed c3105trr_closed
theorem c3105t_closed : every (GhostNGram.checkLocal c3105M c3105S 1) c3105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3105tl c3105tr (by decide +kernel) c3105tl_closed c3105tr_closed
noncomputable def c3105 : VerifiedNonhalting4 := ⟨c3105M,
  GhostNGram.check_neverHalts c3105M c3105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3105t_closed)⟩
noncomputable def c3106M : Machine 4 := unpackMachine4 1059981277
noncomputable def c3106tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3330c0cf0300f000c0c30f0c30f0
noncomputable def c3106tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc70f13f33fcc03c43f1
noncomputable def c3106tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c3106tll c3106tlr
noncomputable def c3106trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc008ffdfff43fdc3f4cfdf3f73fd
noncomputable def c3106trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccffefffbcfe30fb0fe33fb3fe
noncomputable def c3106tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c3106trl c3106trr
noncomputable def c3106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3106tl c3106tr
noncomputable def c3106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3106t⟩
theorem c3106tll_closed : every (GhostNGram.checkLocal c3106M c3106S 1) c3106tll.values = true := by
  decide +kernel
theorem c3106tlr_closed : every (GhostNGram.checkLocal c3106M c3106S 1) c3106tlr.values = true := by
  decide +kernel
theorem c3106tl_closed : every (GhostNGram.checkLocal c3106M c3106S 1) c3106tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c3106tll c3106tlr (by decide +kernel) c3106tll_closed c3106tlr_closed
theorem c3106trl_closed : every (GhostNGram.checkLocal c3106M c3106S 1) c3106trl.values = true := by
  decide +kernel
theorem c3106trr_closed : every (GhostNGram.checkLocal c3106M c3106S 1) c3106trr.values = true := by
  decide +kernel
theorem c3106tr_closed : every (GhostNGram.checkLocal c3106M c3106S 1) c3106tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c3106trl c3106trr (by decide +kernel) c3106trl_closed c3106trr_closed
theorem c3106t_closed : every (GhostNGram.checkLocal c3106M c3106S 1) c3106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3106tl c3106tr (by decide +kernel) c3106tl_closed c3106tr_closed
noncomputable def c3106 : VerifiedNonhalting4 := ⟨c3106M,
  GhostNGram.check_neverHalts c3106M c3106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3106t_closed)⟩
noncomputable def c3107M : Machine 4 := unpackMachine4 1123981277
noncomputable def c3107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f4ff1ffc43f103c70f1cfc4fcc3333ccc303003030c3c30f033fcc
noncomputable def c3107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccffefffbcfec3f8cfecffb03efff7002cff4cfdf3f43fd3ff4c3e
noncomputable def c3107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3107tl c3107tr
noncomputable def c3107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3107t⟩
theorem c3107tl_closed : every (GhostNGram.checkLocal c3107M c3107S 1) c3107tl.values = true := by
  decide +kernel
theorem c3107tr_closed : every (GhostNGram.checkLocal c3107M c3107S 1) c3107tr.values = true := by
  decide +kernel
theorem c3107t_closed : every (GhostNGram.checkLocal c3107M c3107S 1) c3107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3107tl c3107tr (by decide +kernel) c3107tl_closed c3107tr_closed
noncomputable def c3107 : VerifiedNonhalting4 := ⟨c3107M,
  GhostNGram.check_neverHalts c3107M c3107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3107t_closed)⟩
noncomputable def c3108M : Machine 4 := unpackMachine4 292781277
noncomputable def c3108tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc3333ccc3f30c0c00c0c30f0c3c0c
noncomputable def c3108tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40fdc3f4ff1c3c43f1cfc7ff1
noncomputable def c3108tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3108tll c3108tlr
noncomputable def c3108trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fb03e30fbffd0ff73fd3ff7002
noncomputable def c3108trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00f003300fffef3fb3fe3ff8003
noncomputable def c3108tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3108trl c3108trr
noncomputable def c3108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3108tl c3108tr
noncomputable def c3108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3108t⟩
theorem c3108tll_closed : every (GhostNGram.checkLocal c3108M c3108S 1) c3108tll.values = true := by
  decide +kernel
theorem c3108tlr_closed : every (GhostNGram.checkLocal c3108M c3108S 1) c3108tlr.values = true := by
  decide +kernel
theorem c3108tl_closed : every (GhostNGram.checkLocal c3108M c3108S 1) c3108tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3108tll c3108tlr (by decide +kernel) c3108tll_closed c3108tlr_closed
theorem c3108trl_closed : every (GhostNGram.checkLocal c3108M c3108S 1) c3108trl.values = true := by
  decide +kernel
theorem c3108trr_closed : every (GhostNGram.checkLocal c3108M c3108S 1) c3108trr.values = true := by
  decide +kernel
theorem c3108tr_closed : every (GhostNGram.checkLocal c3108M c3108S 1) c3108tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3108trl c3108trr (by decide +kernel) c3108trl_closed c3108trr_closed
theorem c3108t_closed : every (GhostNGram.checkLocal c3108M c3108S 1) c3108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3108tl c3108tr (by decide +kernel) c3108tl_closed c3108tr_closed
noncomputable def c3108 : VerifiedNonhalting4 := ⟨c3108M,
  GhostNGram.check_neverHalts c3108M c3108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3108t_closed)⟩
noncomputable def c3109M : Machine 4 := unpackMachine4 484781277
noncomputable def c3109tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7ccc3f33fcc3033c0c00c0c30f0c0ccc
noncomputable def c3109tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dffc403dc0f73f133c7cf10fc4ff1
noncomputable def c3109tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3109tll c3109tlr
noncomputable def c3109trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f8ffdfff7002f3f43fd03f70fd33f73fd
noncomputable def c3109trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c033ffbffe300fcfef0fb0fe33fb3fe
noncomputable def c3109tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3109trl c3109trr
noncomputable def c3109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3109tl c3109tr
noncomputable def c3109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3109t⟩
theorem c3109tll_closed : every (GhostNGram.checkLocal c3109M c3109S 1) c3109tll.values = true := by
  decide +kernel
theorem c3109tlr_closed : every (GhostNGram.checkLocal c3109M c3109S 1) c3109tlr.values = true := by
  decide +kernel
theorem c3109tl_closed : every (GhostNGram.checkLocal c3109M c3109S 1) c3109tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3109tll c3109tlr (by decide +kernel) c3109tll_closed c3109tlr_closed
theorem c3109trl_closed : every (GhostNGram.checkLocal c3109M c3109S 1) c3109trl.values = true := by
  decide +kernel
theorem c3109trr_closed : every (GhostNGram.checkLocal c3109M c3109S 1) c3109trr.values = true := by
  decide +kernel
theorem c3109tr_closed : every (GhostNGram.checkLocal c3109M c3109S 1) c3109tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3109trl c3109trr (by decide +kernel) c3109trl_closed c3109trr_closed
theorem c3109t_closed : every (GhostNGram.checkLocal c3109M c3109S 1) c3109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3109tl c3109tr (by decide +kernel) c3109tl_closed c3109tr_closed
noncomputable def c3109 : VerifiedNonhalting4 := ⟨c3109M,
  GhostNGram.check_neverHalts c3109M c3109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3109t_closed)⟩
noncomputable def c3110M : Machine 4 := unpackMachine4 548781277
noncomputable def c3110tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc3333ccc3f30c0c00c0c30f0c3c0c
noncomputable def c3110tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40fdc3f4ff1c3c43f1cfc7ff1
noncomputable def c3110tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3110tll c3110tlr
noncomputable def c3110trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f803ec0fbffd0ff73fd3ff7002
noncomputable def c3110trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fffe300f3fec3f8cfef3f8ffe
noncomputable def c3110tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3110trl c3110trr
noncomputable def c3110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3110tl c3110tr
noncomputable def c3110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3110t⟩
theorem c3110tll_closed : every (GhostNGram.checkLocal c3110M c3110S 1) c3110tll.values = true := by
  decide +kernel
theorem c3110tlr_closed : every (GhostNGram.checkLocal c3110M c3110S 1) c3110tlr.values = true := by
  decide +kernel
theorem c3110tl_closed : every (GhostNGram.checkLocal c3110M c3110S 1) c3110tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3110tll c3110tlr (by decide +kernel) c3110tll_closed c3110tlr_closed
theorem c3110trl_closed : every (GhostNGram.checkLocal c3110M c3110S 1) c3110trl.values = true := by
  decide +kernel
theorem c3110trr_closed : every (GhostNGram.checkLocal c3110M c3110S 1) c3110trr.values = true := by
  decide +kernel
theorem c3110tr_closed : every (GhostNGram.checkLocal c3110M c3110S 1) c3110tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3110trl c3110trr (by decide +kernel) c3110trl_closed c3110trr_closed
theorem c3110t_closed : every (GhostNGram.checkLocal c3110M c3110S 1) c3110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3110tl c3110tr (by decide +kernel) c3110tl_closed c3110tr_closed
noncomputable def c3110 : VerifiedNonhalting4 := ⟨c3110M,
  GhostNGram.check_neverHalts c3110M c3110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3110t_closed)⟩
noncomputable def c3111M : Machine 4 := unpackMachine4 932781277
noncomputable def c3111tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f30cccf330c0c00c0c30f0c3c0c
noncomputable def c3111tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f7ff103f73f103c70f10fc4ff1
noncomputable def c3111tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c3111tll c3111tlr
noncomputable def c3111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfffe30cf3fe33fbcfe3ff8c3ec00b03e3ff7cfd0ff73fdfff70fe
noncomputable def c3111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3111tl c3111tr
noncomputable def c3111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3111t⟩
theorem c3111tll_closed : every (GhostNGram.checkLocal c3111M c3111S 1) c3111tll.values = true := by
  decide +kernel
theorem c3111tlr_closed : every (GhostNGram.checkLocal c3111M c3111S 1) c3111tlr.values = true := by
  decide +kernel
theorem c3111tl_closed : every (GhostNGram.checkLocal c3111M c3111S 1) c3111tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c3111tll c3111tlr (by decide +kernel) c3111tll_closed c3111tlr_closed
theorem c3111tr_closed : every (GhostNGram.checkLocal c3111M c3111S 1) c3111tr.values = true := by
  decide +kernel
theorem c3111t_closed : every (GhostNGram.checkLocal c3111M c3111S 1) c3111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3111tl c3111tr (by decide +kernel) c3111tl_closed c3111tr_closed
noncomputable def c3111 : VerifiedNonhalting4 := ⟨c3111M,
  GhostNGram.check_neverHalts c3111M c3111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3111t_closed)⟩
noncomputable def c3112M : Machine 4 := unpackMachine4 1188781277
noncomputable def c3112tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f30cccf330c0c00c0c30f0c3c0c
noncomputable def c3112tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f7ff103f73f103c70f10fc4ff1
noncomputable def c3112tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c3112tll c3112tlr
noncomputable def c3112trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fb002c0f8ffdf3f43fdcff7ffd
noncomputable def c3112trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfffe30cf3fec3f8cfef3f8ffe
noncomputable def c3112tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c3112trl c3112trr
noncomputable def c3112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3112tl c3112tr
noncomputable def c3112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3112t⟩
theorem c3112tll_closed : every (GhostNGram.checkLocal c3112M c3112S 1) c3112tll.values = true := by
  decide +kernel
theorem c3112tlr_closed : every (GhostNGram.checkLocal c3112M c3112S 1) c3112tlr.values = true := by
  decide +kernel
theorem c3112tl_closed : every (GhostNGram.checkLocal c3112M c3112S 1) c3112tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c3112tll c3112tlr (by decide +kernel) c3112tll_closed c3112tlr_closed
theorem c3112trl_closed : every (GhostNGram.checkLocal c3112M c3112S 1) c3112trl.values = true := by
  decide +kernel
theorem c3112trr_closed : every (GhostNGram.checkLocal c3112M c3112S 1) c3112trr.values = true := by
  decide +kernel
theorem c3112tr_closed : every (GhostNGram.checkLocal c3112M c3112S 1) c3112tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c3112trl c3112trr (by decide +kernel) c3112trl_closed c3112trr_closed
theorem c3112t_closed : every (GhostNGram.checkLocal c3112M c3112S 1) c3112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3112tl c3112tr (by decide +kernel) c3112tl_closed c3112tr_closed
noncomputable def c3112 : VerifiedNonhalting4 := ⟨c3112M,
  GhostNGram.check_neverHalts c3112M c3112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3112t_closed)⟩
noncomputable def c3113M : Machine 4 := unpackMachine4 101581277
noncomputable def c3113tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfccf030cccf333c3000c303030c0c0c
noncomputable def c3113tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc7cf103c70f133c43f1
noncomputable def c3113tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c3113tll c3113tlr
noncomputable def c3113trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e3ff7ffdc0c83fdc3f4cfdf3f73fd
noncomputable def c3113trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300cffefffbcfef0fb0fe33fb3fe
noncomputable def c3113tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3113trl c3113trr
noncomputable def c3113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3113tl c3113tr
noncomputable def c3113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3113t⟩
theorem c3113tll_closed : every (GhostNGram.checkLocal c3113M c3113S 1) c3113tll.values = true := by
  decide +kernel
theorem c3113tlr_closed : every (GhostNGram.checkLocal c3113M c3113S 1) c3113tlr.values = true := by
  decide +kernel
theorem c3113tl_closed : every (GhostNGram.checkLocal c3113M c3113S 1) c3113tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c3113tll c3113tlr (by decide +kernel) c3113tll_closed c3113tlr_closed
theorem c3113trl_closed : every (GhostNGram.checkLocal c3113M c3113S 1) c3113trl.values = true := by
  decide +kernel
theorem c3113trr_closed : every (GhostNGram.checkLocal c3113M c3113S 1) c3113trr.values = true := by
  decide +kernel
theorem c3113tr_closed : every (GhostNGram.checkLocal c3113M c3113S 1) c3113tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3113trl c3113trr (by decide +kernel) c3113trl_closed c3113trr_closed
theorem c3113t_closed : every (GhostNGram.checkLocal c3113M c3113S 1) c3113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3113tl c3113tr (by decide +kernel) c3113tl_closed c3113tr_closed
noncomputable def c3113 : VerifiedNonhalting4 := ⟨c3113M,
  GhostNGram.check_neverHalts c3113M c3113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3113t_closed)⟩
noncomputable def c3114M : Machine 4 := unpackMachine4 165581277
noncomputable def c3114tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc3333ccc3f30c0c00c0c30f0c3c0c
noncomputable def c3114tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f7ff103f73f103c70f10fc4ff1
noncomputable def c3114tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c3114tll c3114tlr
noncomputable def c3114trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fb03230c8ffdf3f43fdcff7ffd
noncomputable def c3114trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fffe300f3fec3f8cfef3f8ffe
noncomputable def c3114tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3114trl c3114trr
noncomputable def c3114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3114tl c3114tr
noncomputable def c3114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3114t⟩
theorem c3114tll_closed : every (GhostNGram.checkLocal c3114M c3114S 1) c3114tll.values = true := by
  decide +kernel
theorem c3114tlr_closed : every (GhostNGram.checkLocal c3114M c3114S 1) c3114tlr.values = true := by
  decide +kernel
theorem c3114tl_closed : every (GhostNGram.checkLocal c3114M c3114S 1) c3114tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c3114tll c3114tlr (by decide +kernel) c3114tll_closed c3114tlr_closed
theorem c3114trl_closed : every (GhostNGram.checkLocal c3114M c3114S 1) c3114trl.values = true := by
  decide +kernel
theorem c3114trr_closed : every (GhostNGram.checkLocal c3114M c3114S 1) c3114trr.values = true := by
  decide +kernel
theorem c3114tr_closed : every (GhostNGram.checkLocal c3114M c3114S 1) c3114tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3114trl c3114trr (by decide +kernel) c3114trl_closed c3114trr_closed
theorem c3114t_closed : every (GhostNGram.checkLocal c3114M c3114S 1) c3114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3114tl c3114tr (by decide +kernel) c3114tl_closed c3114tr_closed
noncomputable def c3114 : VerifiedNonhalting4 := ⟨c3114M,
  GhostNGram.check_neverHalts c3114M c3114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3114t_closed)⟩
noncomputable def c3115M : Machine 4 := unpackMachine4 229581277
noncomputable def c3115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f4ff1ffc43f103c70f1cfc4fcc3333ccc303003030c3c30f033fcc
noncomputable def c3115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300cffefffbcfec3f8cfecffb03efff7032cff4cfdf3f43fd3ff4c3e
noncomputable def c3115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3115tl c3115tr
noncomputable def c3115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3115t⟩
theorem c3115tl_closed : every (GhostNGram.checkLocal c3115M c3115S 1) c3115tl.values = true := by
  decide +kernel
theorem c3115tr_closed : every (GhostNGram.checkLocal c3115M c3115S 1) c3115tr.values = true := by
  decide +kernel
theorem c3115t_closed : every (GhostNGram.checkLocal c3115M c3115S 1) c3115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3115tl c3115tr (by decide +kernel) c3115tl_closed c3115tr_closed
noncomputable def c3115 : VerifiedNonhalting4 := ⟨c3115M,
  GhostNGram.check_neverHalts c3115M c3115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3115t_closed)⟩
noncomputable def c3116M : Machine 4 := unpackMachine4 293581277
noncomputable def c3116tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f30cccf330c0c00c0c30f0c3c0c
noncomputable def c3116tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f7ff103f73f103c70f10fc4ff1
noncomputable def c3116tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c3116tll c3116tlr
noncomputable def c3116trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fb032c0f8ffdf3f43fdcff7ffd
noncomputable def c3116trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00cffe33fbcfecffbffe
noncomputable def c3116tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c3116trl c3116trr
noncomputable def c3116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3116tl c3116tr
noncomputable def c3116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3116t⟩
theorem c3116tll_closed : every (GhostNGram.checkLocal c3116M c3116S 1) c3116tll.values = true := by
  decide +kernel
theorem c3116tlr_closed : every (GhostNGram.checkLocal c3116M c3116S 1) c3116tlr.values = true := by
  decide +kernel
theorem c3116tl_closed : every (GhostNGram.checkLocal c3116M c3116S 1) c3116tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c3116tll c3116tlr (by decide +kernel) c3116tll_closed c3116tlr_closed
theorem c3116trl_closed : every (GhostNGram.checkLocal c3116M c3116S 1) c3116trl.values = true := by
  decide +kernel
theorem c3116trr_closed : every (GhostNGram.checkLocal c3116M c3116S 1) c3116trr.values = true := by
  decide +kernel
theorem c3116tr_closed : every (GhostNGram.checkLocal c3116M c3116S 1) c3116tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c3116trl c3116trr (by decide +kernel) c3116trl_closed c3116trr_closed
theorem c3116t_closed : every (GhostNGram.checkLocal c3116M c3116S 1) c3116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3116tl c3116tr (by decide +kernel) c3116tl_closed c3116tr_closed
noncomputable def c3116 : VerifiedNonhalting4 := ⟨c3116M,
  GhostNGram.check_neverHalts c3116M c3116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3116t_closed)⟩
noncomputable def c3117M : Machine 4 := unpackMachine4 421581277
noncomputable def c3117tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccc3033c0c333000c00c0c30f0c300c
noncomputable def c3117tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4ff1ffc43f1ff300f1c3c73f1
noncomputable def c3117tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c3117tll c3117tlr
noncomputable def c3117trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cbffd00cb3fd33f7cfd0ff4ffd
noncomputable def c3117trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300cffefffbcfe30fb0fe33fb3fe
noncomputable def c3117tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c3117trl c3117trr
noncomputable def c3117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3117tl c3117tr
noncomputable def c3117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3117t⟩
theorem c3117tll_closed : every (GhostNGram.checkLocal c3117M c3117S 1) c3117tll.values = true := by
  decide +kernel
theorem c3117tlr_closed : every (GhostNGram.checkLocal c3117M c3117S 1) c3117tlr.values = true := by
  decide +kernel
theorem c3117tl_closed : every (GhostNGram.checkLocal c3117M c3117S 1) c3117tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c3117tll c3117tlr (by decide +kernel) c3117tll_closed c3117tlr_closed
theorem c3117trl_closed : every (GhostNGram.checkLocal c3117M c3117S 1) c3117trl.values = true := by
  decide +kernel
theorem c3117trr_closed : every (GhostNGram.checkLocal c3117M c3117S 1) c3117trr.values = true := by
  decide +kernel
theorem c3117tr_closed : every (GhostNGram.checkLocal c3117M c3117S 1) c3117tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c3117trl c3117trr (by decide +kernel) c3117trl_closed c3117trr_closed
theorem c3117t_closed : every (GhostNGram.checkLocal c3117M c3117S 1) c3117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3117tl c3117tr (by decide +kernel) c3117tl_closed c3117tr_closed
noncomputable def c3117 : VerifiedNonhalting4 := ⟨c3117M,
  GhostNGram.check_neverHalts c3117M c3117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3117t_closed)⟩
noncomputable def c3118M : Machine 4 := unpackMachine4 485581277
noncomputable def c3118tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc3333ccc3f30c0c00c0c30f0c3c0c
noncomputable def c3118tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d3fc7ff100f43f1c3c4cf1f3c73f1
noncomputable def c3118tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3118tll c3118tlr
noncomputable def c3118trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e3ff7ffdc0c83fdc3f4cfdf3f73fd
noncomputable def c3118trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300cffefffbcfef0fb0fe33fb3fe
noncomputable def c3118tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3118trl c3118trr
noncomputable def c3118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3118tl c3118tr
noncomputable def c3118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3118t⟩
theorem c3118tll_closed : every (GhostNGram.checkLocal c3118M c3118S 1) c3118tll.values = true := by
  decide +kernel
theorem c3118tlr_closed : every (GhostNGram.checkLocal c3118M c3118S 1) c3118tlr.values = true := by
  decide +kernel
theorem c3118tl_closed : every (GhostNGram.checkLocal c3118M c3118S 1) c3118tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3118tll c3118tlr (by decide +kernel) c3118tll_closed c3118tlr_closed
theorem c3118trl_closed : every (GhostNGram.checkLocal c3118M c3118S 1) c3118trl.values = true := by
  decide +kernel
theorem c3118trr_closed : every (GhostNGram.checkLocal c3118M c3118S 1) c3118trr.values = true := by
  decide +kernel
theorem c3118tr_closed : every (GhostNGram.checkLocal c3118M c3118S 1) c3118tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3118trl c3118trr (by decide +kernel) c3118trl_closed c3118trr_closed
theorem c3118t_closed : every (GhostNGram.checkLocal c3118M c3118S 1) c3118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3118tl c3118tr (by decide +kernel) c3118tl_closed c3118tr_closed
noncomputable def c3118 : VerifiedNonhalting4 := ⟨c3118M,
  GhostNGram.check_neverHalts c3118M c3118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3118t_closed)⟩
noncomputable def c3119M : Machine 4 := unpackMachine4 549581277
noncomputable def c3119tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f30cccf330c0c00c0c30f0c3c0c
noncomputable def c3119tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f7ff103f73f103c70f10fc4ff1
noncomputable def c3119tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c3119tll c3119tlr
noncomputable def c3119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300cffefffbcfec3f8cfecffb03ec0c803e3ff7cfd0ff73fdfff4c3e
noncomputable def c3119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3119tl c3119tr
noncomputable def c3119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3119t⟩
theorem c3119tll_closed : every (GhostNGram.checkLocal c3119M c3119S 1) c3119tll.values = true := by
  decide +kernel
theorem c3119tlr_closed : every (GhostNGram.checkLocal c3119M c3119S 1) c3119tlr.values = true := by
  decide +kernel
theorem c3119tl_closed : every (GhostNGram.checkLocal c3119M c3119S 1) c3119tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c3119tll c3119tlr (by decide +kernel) c3119tll_closed c3119tlr_closed
theorem c3119tr_closed : every (GhostNGram.checkLocal c3119M c3119S 1) c3119tr.values = true := by
  decide +kernel
theorem c3119t_closed : every (GhostNGram.checkLocal c3119M c3119S 1) c3119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3119tl c3119tr (by decide +kernel) c3119tl_closed c3119tr_closed
noncomputable def c3119 : VerifiedNonhalting4 := ⟨c3119M,
  GhostNGram.check_neverHalts c3119M c3119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3119t_closed)⟩
noncomputable def c3120M : Machine 4 := unpackMachine4 741581277
noncomputable def c3120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f4ff1ffc43f103c70f1cfc4fcc3333ccc303003030c3c30f033fcc
noncomputable def c3120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ccffefffbcfec3f8cfecffb03efff7032cff4cfdf3f43fd3ff4c3e
noncomputable def c3120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3120tl c3120tr
noncomputable def c3120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3120t⟩
theorem c3120tl_closed : every (GhostNGram.checkLocal c3120M c3120S 1) c3120tl.values = true := by
  decide +kernel
theorem c3120tr_closed : every (GhostNGram.checkLocal c3120M c3120S 1) c3120tr.values = true := by
  decide +kernel
theorem c3120t_closed : every (GhostNGram.checkLocal c3120M c3120S 1) c3120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3120tl c3120tr (by decide +kernel) c3120tl_closed c3120tr_closed
noncomputable def c3120 : VerifiedNonhalting4 := ⟨c3120M,
  GhostNGram.check_neverHalts c3120M c3120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3120t_closed)⟩
noncomputable def c3121M : Machine 4 := unpackMachine4 805581277
noncomputable def c3121tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc3333ccc3f30c0c00c0c30f0c3c0c
noncomputable def c3121tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f7ff103f73f103c70f10fc4ff1
noncomputable def c3121tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c3121tll c3121tlr
noncomputable def c3121trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fb032f0c8ffdf3f43fdcff7ffd
noncomputable def c3121trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfffe30cf3fec3f8cfef3f8ffe
noncomputable def c3121tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3121trl c3121trr
noncomputable def c3121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3121tl c3121tr
noncomputable def c3121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3121t⟩
theorem c3121tll_closed : every (GhostNGram.checkLocal c3121M c3121S 1) c3121tll.values = true := by
  decide +kernel
theorem c3121tlr_closed : every (GhostNGram.checkLocal c3121M c3121S 1) c3121tlr.values = true := by
  decide +kernel
theorem c3121tl_closed : every (GhostNGram.checkLocal c3121M c3121S 1) c3121tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c3121tll c3121tlr (by decide +kernel) c3121tll_closed c3121tlr_closed
theorem c3121trl_closed : every (GhostNGram.checkLocal c3121M c3121S 1) c3121trl.values = true := by
  decide +kernel
theorem c3121trr_closed : every (GhostNGram.checkLocal c3121M c3121S 1) c3121trr.values = true := by
  decide +kernel
theorem c3121tr_closed : every (GhostNGram.checkLocal c3121M c3121S 1) c3121tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3121trl c3121trr (by decide +kernel) c3121trl_closed c3121trr_closed
theorem c3121t_closed : every (GhostNGram.checkLocal c3121M c3121S 1) c3121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3121tl c3121tr (by decide +kernel) c3121tl_closed c3121tr_closed
noncomputable def c3121 : VerifiedNonhalting4 := ⟨c3121M,
  GhostNGram.check_neverHalts c3121M c3121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3121t_closed)⟩
noncomputable def c3122M : Machine 4 := unpackMachine4 869581277
noncomputable def c3122tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f30cccf330c0c00c0c30f0c3c0c
noncomputable def c3122tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f7ff103f73f103c70f10fc4ff1
noncomputable def c3122tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c3122tll c3122tlr
noncomputable def c3122trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fb032f0c8ffdf3f43fdcff7ffd
noncomputable def c3122trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfffe30cf3fec3f8cfef3f8ffe
noncomputable def c3122tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3122trl c3122trr
noncomputable def c3122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3122tl c3122tr
noncomputable def c3122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3122t⟩
theorem c3122tll_closed : every (GhostNGram.checkLocal c3122M c3122S 1) c3122tll.values = true := by
  decide +kernel
theorem c3122tlr_closed : every (GhostNGram.checkLocal c3122M c3122S 1) c3122tlr.values = true := by
  decide +kernel
theorem c3122tl_closed : every (GhostNGram.checkLocal c3122M c3122S 1) c3122tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c3122tll c3122tlr (by decide +kernel) c3122tll_closed c3122tlr_closed
theorem c3122trl_closed : every (GhostNGram.checkLocal c3122M c3122S 1) c3122trl.values = true := by
  decide +kernel
theorem c3122trr_closed : every (GhostNGram.checkLocal c3122M c3122S 1) c3122trr.values = true := by
  decide +kernel
theorem c3122tr_closed : every (GhostNGram.checkLocal c3122M c3122S 1) c3122tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3122trl c3122trr (by decide +kernel) c3122trl_closed c3122trr_closed
theorem c3122t_closed : every (GhostNGram.checkLocal c3122M c3122S 1) c3122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3122tl c3122tr (by decide +kernel) c3122tl_closed c3122tr_closed
noncomputable def c3122 : VerifiedNonhalting4 := ⟨c3122M,
  GhostNGram.check_neverHalts c3122M c3122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3122t_closed)⟩
noncomputable def c3123M : Machine 4 := unpackMachine4 933581277
noncomputable def c3123tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f30cccf330c0c00c0c30f0c3c0c
noncomputable def c3123tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f7ff103f73f103c70f10fc4ff1
noncomputable def c3123tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c3123tll c3123tlr
noncomputable def c3123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfffe30cf3fe33fbcfe3ff8c3ec0cb03e3ff7cfd0ff73fdfff70fe
noncomputable def c3123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3123tl c3123tr
noncomputable def c3123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3123t⟩
theorem c3123tll_closed : every (GhostNGram.checkLocal c3123M c3123S 1) c3123tll.values = true := by
  decide +kernel
theorem c3123tlr_closed : every (GhostNGram.checkLocal c3123M c3123S 1) c3123tlr.values = true := by
  decide +kernel
theorem c3123tl_closed : every (GhostNGram.checkLocal c3123M c3123S 1) c3123tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c3123tll c3123tlr (by decide +kernel) c3123tll_closed c3123tlr_closed
theorem c3123tr_closed : every (GhostNGram.checkLocal c3123M c3123S 1) c3123tr.values = true := by
  decide +kernel
theorem c3123t_closed : every (GhostNGram.checkLocal c3123M c3123S 1) c3123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3123tl c3123tr (by decide +kernel) c3123tl_closed c3123tr_closed
noncomputable def c3123 : VerifiedNonhalting4 := ⟨c3123M,
  GhostNGram.check_neverHalts c3123M c3123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3123t_closed)⟩
noncomputable def c3124M : Machine 4 := unpackMachine4 1061581277
noncomputable def c3124tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccc03330cc3330c0c00c0c30f0c3c0c
noncomputable def c3124tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4ff1ffc43f1ff300f1c3c73f1
noncomputable def c3124tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c3124tll c3124tlr
noncomputable def c3124trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfbffdc0cb3fd33f7cfd0ff4ffd
noncomputable def c3124trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccffefffbcfe30fb0fe33fb3fe
noncomputable def c3124tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c3124trl c3124trr
noncomputable def c3124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3124tl c3124tr
noncomputable def c3124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3124t⟩
theorem c3124tll_closed : every (GhostNGram.checkLocal c3124M c3124S 1) c3124tll.values = true := by
  decide +kernel
theorem c3124tlr_closed : every (GhostNGram.checkLocal c3124M c3124S 1) c3124tlr.values = true := by
  decide +kernel
theorem c3124tl_closed : every (GhostNGram.checkLocal c3124M c3124S 1) c3124tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c3124tll c3124tlr (by decide +kernel) c3124tll_closed c3124tlr_closed
theorem c3124trl_closed : every (GhostNGram.checkLocal c3124M c3124S 1) c3124trl.values = true := by
  decide +kernel
theorem c3124trr_closed : every (GhostNGram.checkLocal c3124M c3124S 1) c3124trr.values = true := by
  decide +kernel
theorem c3124tr_closed : every (GhostNGram.checkLocal c3124M c3124S 1) c3124tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c3124trl c3124trr (by decide +kernel) c3124trl_closed c3124trr_closed
theorem c3124t_closed : every (GhostNGram.checkLocal c3124M c3124S 1) c3124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3124tl c3124tr (by decide +kernel) c3124tl_closed c3124tr_closed
noncomputable def c3124 : VerifiedNonhalting4 := ⟨c3124M,
  GhostNGram.check_neverHalts c3124M c3124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3124t_closed)⟩
noncomputable def c3125M : Machine 4 := unpackMachine4 1125581277
noncomputable def c3125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f4ff1ffc43f103c70f1cfc4fcc3333ccc303003030c3c30f033fcc
noncomputable def c3125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ccffefffbcfec3f8cfecffb03efff7032cff4cfdf3f43fd3ff4c3e
noncomputable def c3125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3125tl c3125tr
noncomputable def c3125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3125t⟩
theorem c3125tl_closed : every (GhostNGram.checkLocal c3125M c3125S 1) c3125tl.values = true := by
  decide +kernel
theorem c3125tr_closed : every (GhostNGram.checkLocal c3125M c3125S 1) c3125tr.values = true := by
  decide +kernel
theorem c3125t_closed : every (GhostNGram.checkLocal c3125M c3125S 1) c3125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3125tl c3125tr (by decide +kernel) c3125tl_closed c3125tr_closed
noncomputable def c3125 : VerifiedNonhalting4 := ⟨c3125M,
  GhostNGram.check_neverHalts c3125M c3125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3125t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
