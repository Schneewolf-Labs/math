import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part177
noncomputable def c1066M : Machine 4 := unpackMachine4 7723437237
noncomputable def c1066tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3c7f0f1033c400f13f033fc0c3c3c40c0cf0cc3f00c00cc00030f00c3f03030cc03c0c
noncomputable def c1066tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f30f0cc3cf30f3ccfbf03e0ccfbf33efc3cbf0323c3cbf0cdff3c4f0cd3c0c8303e
noncomputable def c1066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c1066tl c1066tr
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1066t⟩
theorem c1066tl_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tl.values = true := by
  decide +kernel
theorem c1066tr_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tr.values = true := by
  decide +kernel
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c1066tl c1066tr (by decide +kernel) c1066tl_closed c1066tr_closed
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 7723437337
noncomputable def c1067tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcc03c7f0cf030f0cf333ff00033f3000c3c30f3c0c0c
noncomputable def c1067tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f30f8f3e0c3ff32f3cbfcdf334fcdf0cbff2
noncomputable def c1067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1067tl c1067tr
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1067t⟩
theorem c1067tl_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tl.values = true := by
  decide +kernel
theorem c1067tr_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tr.values = true := by
  decide +kernel
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1067tl c1067tr (by decide +kernel) c1067tl_closed c1067tr_closed
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 7723437357
noncomputable def c1068tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccc3fc303ccc00c30000c0f030fc0c0fc30
noncomputable def c1068tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c40c0c000c7f3f0ffcc3f0f0ff3c3fff0
noncomputable def c1068tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65328) c1068tll c1068tlr
noncomputable def c1068tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3c030f0cc3c303e3ccc8ff320f0f83c320c0c8f0323cf34f0cd0f334fccd3ff34fc32
noncomputable def c1068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1068tl c1068tr
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1068t⟩
theorem c1068tll_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068tll.values = true := by
  decide +kernel
theorem c1068tlr_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068tlr.values = true := by
  decide +kernel
theorem c1068tl_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65328) c1068tll c1068tlr (by decide +kernel) c1068tll_closed c1068tlr_closed
theorem c1068tr_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068tr.values = true := by
  decide +kernel
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1068tl c1068tr (by decide +kernel) c1068tl_closed c1068tr_closed
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 7723437457
noncomputable def c1069tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c00f0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c1069tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d03c7cf1ffc4f31fff0c31f0c7f31
noncomputable def c1069tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1069tll c1069tlr
noncomputable def c1069trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3efccbcf2ffcbfcd3337ccd3f37c32
noncomputable def c1069trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3fffe3cfbf3ef3f8c0f
noncomputable def c1069tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1069trl c1069trr
noncomputable def c1069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1069tl c1069tr
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1069t⟩
theorem c1069tll_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tll.values = true := by
  decide +kernel
theorem c1069tlr_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tlr.values = true := by
  decide +kernel
theorem c1069tl_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1069tll c1069tlr (by decide +kernel) c1069tll_closed c1069tlr_closed
theorem c1069trl_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069trl.values = true := by
  decide +kernel
theorem c1069trr_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069trr.values = true := by
  decide +kernel
theorem c1069tr_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1069trl c1069trr (by decide +kernel) c1069trl_closed c1069trr_closed
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1069tl c1069tr (by decide +kernel) c1069tl_closed c1069tr_closed
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 7723437477
noncomputable def c1070tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcd3337ccdfff3f3cf3f00f130f3ff000f3f3000c3c30f3c3c3c
noncomputable def c1070tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0ff3f8f3efcfbffe30fbcf2ffc8f3230cbc32fccbc3e
noncomputable def c1070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1070tl c1070tr
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1070t⟩
theorem c1070tl_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070tl.values = true := by
  decide +kernel
theorem c1070tr_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070tr.values = true := by
  decide +kernel
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1070tl c1070tr (by decide +kernel) c1070tl_closed c1070tr_closed
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 7723437537
noncomputable def c1071tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3c0fc3ff000f00f000c3c30fcc3cf0
noncomputable def c1071tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff3ffc03c7cfcfcf00fc33f03fc
noncomputable def c1071tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1071tll c1071tlr
noncomputable def c1071trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef3cbff230fbc32f334fcdff37f32
noncomputable def c1071trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cffefcf8cfef3fbffe
noncomputable def c1071tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1071trl c1071trr
noncomputable def c1071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1071tl c1071tr
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1071t⟩
theorem c1071tll_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071tll.values = true := by
  decide +kernel
theorem c1071tlr_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071tlr.values = true := by
  decide +kernel
theorem c1071tl_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1071tll c1071tlr (by decide +kernel) c1071tll_closed c1071tlr_closed
theorem c1071trl_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071trl.values = true := by
  decide +kernel
theorem c1071trr_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071trr.values = true := by
  decide +kernel
theorem c1071tr_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1071trl c1071trr (by decide +kernel) c1071trl_closed c1071trr_closed
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1071tl c1071tr (by decide +kernel) c1071tl_closed c1071tr_closed
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 7723437557
noncomputable def c1072tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3c003c7fcf0fcfc3fff0fccc3ff30000c3f030ff0c3f0f0
noncomputable def c1072tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0fc3cff320c0f83c3e3c0c8fc323f334f3cd3ff34f332
noncomputable def c1072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1072tl c1072tr
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1072t⟩
theorem c1072tl_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072tl.values = true := by
  decide +kernel
theorem c1072tr_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072tr.values = true := by
  decide +kernel
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1072tl c1072tr (by decide +kernel) c1072tl_closed c1072tr_closed
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 7723437577
noncomputable def c1073tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f003c30f3cf000c3c30fcc3ff0
noncomputable def c1073tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff37ccd3f340f1fcf3cfcfff0ccd
noncomputable def c1073tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1073tll c1073tlr
noncomputable def c1073tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3cffe33fbcfefffbf3ef0f8f3effcbf3203cbcf230f80fe
noncomputable def c1073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1073tl c1073tr
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1073t⟩
theorem c1073tll_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tll.values = true := by
  decide +kernel
theorem c1073tlr_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tlr.values = true := by
  decide +kernel
theorem c1073tl_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1073tll c1073tlr (by decide +kernel) c1073tll_closed c1073tlr_closed
theorem c1073tr_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tr.values = true := by
  decide +kernel
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1073tl c1073tr (by decide +kernel) c1073tl_closed c1073tr_closed
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 9067437217
noncomputable def c1074tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c40c0dff3c3f3f0fffc3f330ffcc00c30000c3f030ff0c3f0f0
noncomputable def c1074tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c3f0f0c0f83c3e0000cfc323ccc8ffcd3f334f3cd3c0c8ff32
noncomputable def c1074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1074tl c1074tr
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1074t⟩
theorem c1074tl_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074tl.values = true := by
  decide +kernel
theorem c1074tr_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074tr.values = true := by
  decide +kernel
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1074tl c1074tr (by decide +kernel) c1074tl_closed c1074tr_closed
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 9131437217
noncomputable def c1075tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f0fc3c3f3303fcc3ff303f0c3fc30000c0f030fc0c0f330
noncomputable def c1075tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3340c31003c40c0d3ffc3fff0ff3c0f3f0fcfc00031
noncomputable def c1075tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64752) c1075tll c1075tlr
noncomputable def c1075trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c830323c0c83c323cf343fcd0f334fccd0cf34ffcd
noncomputable def c1075trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c030f0cc3c0f0f0c0f83c3e3ccc83f323fcc80003
noncomputable def c1075tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1075trl c1075trr
noncomputable def c1075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1075tl c1075tr
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1075t⟩
theorem c1075tll_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075tll.values = true := by
  decide +kernel
theorem c1075tlr_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075tlr.values = true := by
  decide +kernel
theorem c1075tl_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64752) c1075tll c1075tlr (by decide +kernel) c1075tll_closed c1075tlr_closed
theorem c1075trl_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075trl.values = true := by
  decide +kernel
theorem c1075trr_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075trr.values = true := by
  decide +kernel
theorem c1075tr_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1075trl c1075trr (by decide +kernel) c1075trl_closed c1075trr_closed
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1075tl c1075tr (by decide +kernel) c1075tl_closed c1075tr_closed
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 9259437217
noncomputable def c1076tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x17b39ce7601bece739d8017a39ce7601be8e739d846fa39ce76005e80739d806fa01ce763dbe800018000000000600ab38000180a6fa000e7611be80739d8
noncomputable def c1076tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3639cedd408d8e73b75a7b6000edd514d8073b75000a39cedd40004ed0da1453c00337440000ed87150000000ca040004ed02810156000ec740044ed0dd1
noncomputable def c1076tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1219450321368) c1076tll c1076tlr
noncomputable def c1076trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb39dbb0800dce76ec2000a39dbb0800d8e76ec2023639dbb08002800058ea7b60003ac808a0ed0df9003739cedd408dce73b7501560000e0914d8076ec2
noncomputable def c1076trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4e7686f001139da1bc08a0076f63453c01da1bc08a0e7686f000a01db0bc0040ed8a3b00016c3900e9ea000060f000139da05d14f0003a5b
noncomputable def c1076tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 38065893058) c1076trl c1076trr
noncomputable def c1076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 753351541) c1076tl c1076tr
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0xed89cec39d803b4e731ce601cc0018000), (unpackWindows 10 3 5 0x114f53db4536046c00d8114015600200028000), c1076t⟩
theorem c1076tll_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tll.values = true := by
  decide +kernel
theorem c1076tlr_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tlr.values = true := by
  decide +kernel
theorem c1076tl_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1219450321368) c1076tll c1076tlr (by decide +kernel) c1076tll_closed c1076tlr_closed
theorem c1076trl_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076trl.values = true := by
  decide +kernel
theorem c1076trr_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076trr.values = true := by
  decide +kernel
theorem c1076tr_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 38065893058) c1076trl c1076trr (by decide +kernel) c1076trl_closed c1076trr_closed
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 753351541) c1076tl c1076tr (by decide +kernel) c1076tl_closed c1076tr_closed
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 9387437217
noncomputable def c1077tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3034f0cdfcfc3fff0003c7ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c1077tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0fc3c303e0f0f800033f0c8f3323cf34ffcd3c0c8ff32
noncomputable def c1077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c1077tl c1077tr
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1077t⟩
theorem c1077tl_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077tl.values = true := by
  decide +kernel
theorem c1077tr_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077tr.values = true := by
  decide +kernel
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c1077tl c1077tr (by decide +kernel) c1077tl_closed c1077tr_closed
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 9451437217
noncomputable def c1078tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f0fc3c3f3303fcc3ff303f0c3fc30000c0f030fc0c0f330
noncomputable def c1078tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3340c31003c40c0d3ffc3fff0ff3c0f3f0fcfc00031
noncomputable def c1078tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64752) c1078tll c1078tlr
noncomputable def c1078trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c830323c0c83c323cf343fcd0f334fccd0cf34ffcd
noncomputable def c1078trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c030f0cc3c0f0f0c0f83c3e3ccc83f323fcc80003
noncomputable def c1078tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1078trl c1078trr
noncomputable def c1078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1078tl c1078tr
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1078t⟩
theorem c1078tll_closed : every (GhostNGram.checkLocal c1078M c1078S 2) c1078tll.values = true := by
  decide +kernel
theorem c1078tlr_closed : every (GhostNGram.checkLocal c1078M c1078S 2) c1078tlr.values = true := by
  decide +kernel
theorem c1078tl_closed : every (GhostNGram.checkLocal c1078M c1078S 2) c1078tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64752) c1078tll c1078tlr (by decide +kernel) c1078tll_closed c1078tlr_closed
theorem c1078trl_closed : every (GhostNGram.checkLocal c1078M c1078S 2) c1078trl.values = true := by
  decide +kernel
theorem c1078trr_closed : every (GhostNGram.checkLocal c1078M c1078S 2) c1078trr.values = true := by
  decide +kernel
theorem c1078tr_closed : every (GhostNGram.checkLocal c1078M c1078S 2) c1078tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1078trl c1078trr (by decide +kernel) c1078trl_closed c1078trr_closed
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 2) c1078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1078tl c1078tr (by decide +kernel) c1078tl_closed c1078tr_closed
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 9515437217
noncomputable def c1079tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33400f103037f3f0fc3c3fcf0fffc03f300ccc3f3300f0c000300c0c3f030ff0c3ff30
noncomputable def c1079tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3c03030cc3c3c3e3fcc8303e0000cfc323c0c80c323ff340ccd3f334f3cd000c8f332
noncomputable def c1079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1079tl c1079tr
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1079t⟩
theorem c1079tl_closed : every (GhostNGram.checkLocal c1079M c1079S 2) c1079tl.values = true := by
  decide +kernel
theorem c1079tr_closed : every (GhostNGram.checkLocal c1079M c1079S 2) c1079tr.values = true := by
  decide +kernel
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 2) c1079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1079tl c1079tr (by decide +kernel) c1079tl_closed c1079tr_closed
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 9579437217
noncomputable def c1080tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3034f0cdfcfc3fff0003c7ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c1080tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0fc3c303e0f0f800033f0c8f3323cf34ffcd3c0c8ff32
noncomputable def c1080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c1080tl c1080tr
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1080t⟩
theorem c1080tl_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080tl.values = true := by
  decide +kernel
theorem c1080tr_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080tr.values = true := by
  decide +kernel
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c1080tl c1080tr (by decide +kernel) c1080tl_closed c1080tr_closed
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 9707437217
noncomputable def c1081tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c3f330ffcc03c30000c03030fc0c3fc30
noncomputable def c1081tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3037fff0003c7f3f00f3c3fcf00cfc03ff0
noncomputable def c1081tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258288) c1081tll c1081tlr
noncomputable def c1081trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c8ffcd3c0c8f3cd3c334fccd00f340fcd
noncomputable def c1081trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c0f330cc3c00333fcc8303e0f0f80333
noncomputable def c1081tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c1081trl c1081trr
noncomputable def c1081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1081tl c1081tr
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1081t⟩
theorem c1081tll_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081tll.values = true := by
  decide +kernel
theorem c1081tlr_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081tlr.values = true := by
  decide +kernel
theorem c1081tl_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258288) c1081tll c1081tlr (by decide +kernel) c1081tll_closed c1081tlr_closed
theorem c1081trl_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081trl.values = true := by
  decide +kernel
theorem c1081trr_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081trr.values = true := by
  decide +kernel
theorem c1081tr_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c1081trl c1081trr (by decide +kernel) c1081trl_closed c1081trr_closed
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1081tl c1081tr (by decide +kernel) c1081tl_closed c1081tr_closed
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 9771437217
noncomputable def c1082tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1030343031fcfc3fff00f0c7ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c1082tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c3f0f0c0f83c3e000ccfc323ccc8ffcd3f334f3cd3c0c8ff32
noncomputable def c1082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1082tl c1082tr
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1082t⟩
theorem c1082tl_closed : every (GhostNGram.checkLocal c1082M c1082S 2) c1082tl.values = true := by
  decide +kernel
theorem c1082tr_closed : every (GhostNGram.checkLocal c1082M c1082S 2) c1082tr.values = true := by
  decide +kernel
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 2) c1082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1082tl c1082tr (by decide +kernel) c1082tl_closed c1082tr_closed
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 9835437217
noncomputable def c1083tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c3f3303fcc3ff303f0c3fc30000c0f030fc0c0f330
noncomputable def c1083tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3340c31003c40c0dfcfc0fff03f3c3fcf03cfc3fff0
noncomputable def c1083tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258288) c1083tll c1083tlr
noncomputable def c1083trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c830323c0c83c323cf343fcd0f334fccd0cf34ffcd
noncomputable def c1083trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c030f0cc3c0f0f0c0f83c3e3ccc83f323fcc80033
noncomputable def c1083tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1083trl c1083trr
noncomputable def c1083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1083tl c1083tr
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1083t⟩
theorem c1083tll_closed : every (GhostNGram.checkLocal c1083M c1083S 2) c1083tll.values = true := by
  decide +kernel
theorem c1083tlr_closed : every (GhostNGram.checkLocal c1083M c1083S 2) c1083tlr.values = true := by
  decide +kernel
theorem c1083tl_closed : every (GhostNGram.checkLocal c1083M c1083S 2) c1083tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258288) c1083tll c1083tlr (by decide +kernel) c1083tll_closed c1083tlr_closed
theorem c1083trl_closed : every (GhostNGram.checkLocal c1083M c1083S 2) c1083trl.values = true := by
  decide +kernel
theorem c1083trr_closed : every (GhostNGram.checkLocal c1083M c1083S 2) c1083trr.values = true := by
  decide +kernel
theorem c1083tr_closed : every (GhostNGram.checkLocal c1083M c1083S 2) c1083tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1083trl c1083trr (by decide +kernel) c1083trl_closed c1083trr_closed
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 2) c1083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1083tl c1083tr (by decide +kernel) c1083tl_closed c1083tr_closed
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 9899437217
noncomputable def c1084tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f0fc3c3f3303fcc3ff303f0c3fc30000c0f030fc0c0f330
noncomputable def c1084tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0340c31003c4000d3ffc3fff0ff3c0f3f0fcfc00031
noncomputable def c1084tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64752) c1084tlll c1084tllr
noncomputable def c1084tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc337f30d3fc37ff0d3f037fc0dfc0340c0d0f034f30d
noncomputable def c1084tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff37f3cd0ff34ffcdff33433cdfc3343ccd3f334f3cd
noncomputable def c1084tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1084tlrl c1084tlrr
noncomputable def c1084tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c1084tll c1084tlr
noncomputable def c1084trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccff320c0f83c3e0ccc8f3323c0c83c323f0c83f32
noncomputable def c1084trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3cff3333fccfff333f0cffc333c0cff0330f0ccf333
noncomputable def c1084trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c1084trll c1084trlr
noncomputable def c1084trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c3c0f3f03ffc0f0c03cf00ffcfcffff30003ff00f
noncomputable def c1084trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3ff0cfff33ff3cf0fc3cff0f3cc3ff30f03c3fff0f
noncomputable def c1084trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13071) c1084trrl c1084trrr
noncomputable def c1084tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261363) c1084trl c1084trr
noncomputable def c1084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1084tl c1084tr
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c1084t⟩
theorem c1084tlll_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084tlll.values = true := by
  decide +kernel
theorem c1084tllr_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084tllr.values = true := by
  decide +kernel
theorem c1084tll_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64752) c1084tlll c1084tllr (by decide +kernel) c1084tlll_closed c1084tllr_closed
theorem c1084tlrl_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084tlrl.values = true := by
  decide +kernel
theorem c1084tlrr_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084tlrr.values = true := by
  decide +kernel
theorem c1084tlr_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1084tlrl c1084tlrr (by decide +kernel) c1084tlrl_closed c1084tlrr_closed
theorem c1084tl_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c1084tll c1084tlr (by decide +kernel) c1084tll_closed c1084tlr_closed
theorem c1084trll_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084trll.values = true := by
  decide +kernel
theorem c1084trlr_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084trlr.values = true := by
  decide +kernel
theorem c1084trl_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c1084trll c1084trlr (by decide +kernel) c1084trll_closed c1084trlr_closed
theorem c1084trrl_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084trrl.values = true := by
  decide +kernel
theorem c1084trrr_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084trrr.values = true := by
  decide +kernel
theorem c1084trr_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13071) c1084trrl c1084trrr (by decide +kernel) c1084trrl_closed c1084trrr_closed
theorem c1084tr_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261363) c1084trl c1084trr (by decide +kernel) c1084trl_closed c1084trr_closed
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1084tl c1084tr (by decide +kernel) c1084tl_closed c1084tr_closed
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 10027437217
noncomputable def c1085tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17b98074ee0017f4c4634005f8e988d8017fda6236005fc6318d000000000600ab380001800001862460005fe2318d0
noncomputable def c1085tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2af63a769340558003a1d000bda62cb400062ce2810000000ca04000312328100011a38a040000e98615
noncomputable def c1085tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1630430514912) c1085tll c1085tlr
noncomputable def c1085trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xabdf6989b2000b8625638055d30cda62af63a626c80558000382000b18c69f4002e231a7d000b4c469f4002800058e
noncomputable def c1085trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1574ed31bc0005316717000a01d30bc0004634717000b88d3ee8002d316fba00014c3120c0006234717
noncomputable def c1085tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 744705978) c1085trl c1085trr
noncomputable def c1085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 738187663949) c1085tl c1085tr
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xed3a3a77b4c0e98a62d4ed311a463400e94c47118c631a61986240018000), (unpackWindows 4 3 5 0x2af602ac0028000), c1085t⟩
theorem c1085tll_closed : every (GhostNGram.checkLocal c1085M c1085S 2) c1085tll.values = true := by
  decide +kernel
theorem c1085tlr_closed : every (GhostNGram.checkLocal c1085M c1085S 2) c1085tlr.values = true := by
  decide +kernel
theorem c1085tl_closed : every (GhostNGram.checkLocal c1085M c1085S 2) c1085tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1630430514912) c1085tll c1085tlr (by decide +kernel) c1085tll_closed c1085tlr_closed
theorem c1085trl_closed : every (GhostNGram.checkLocal c1085M c1085S 2) c1085trl.values = true := by
  decide +kernel
theorem c1085trr_closed : every (GhostNGram.checkLocal c1085M c1085S 2) c1085trr.values = true := by
  decide +kernel
theorem c1085tr_closed : every (GhostNGram.checkLocal c1085M c1085S 2) c1085tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 744705978) c1085trl c1085trr (by decide +kernel) c1085trl_closed c1085trr_closed
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 2) c1085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 738187663949) c1085tl c1085tr (by decide +kernel) c1085tl_closed c1085tr_closed
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 10091437217
noncomputable def c1086tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3034f0cdfcfc3fff0003c7ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c1086tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0fc3c303e0f0f800333f0c8f3323cf34ffcd3c0c8ff32
noncomputable def c1086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c1086tl c1086tr
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1086t⟩
theorem c1086tl_closed : every (GhostNGram.checkLocal c1086M c1086S 2) c1086tl.values = true := by
  decide +kernel
theorem c1086tr_closed : every (GhostNGram.checkLocal c1086M c1086S 2) c1086tr.values = true := by
  decide +kernel
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 2) c1086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c1086tl c1086tr (by decide +kernel) c1086tl_closed c1086tr_closed
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 10219437217
noncomputable def c1087tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cd3f33400f1fcfc3fff003037ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c1087tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f0fc3c03f3000cc00f303fccff320c0f8fc323ff34f0323ccc83c3e
noncomputable def c1087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1087tl c1087tr
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1087t⟩
theorem c1087tl_closed : every (GhostNGram.checkLocal c1087M c1087S 2) c1087tl.values = true := by
  decide +kernel
theorem c1087tr_closed : every (GhostNGram.checkLocal c1087M c1087S 2) c1087tr.values = true := by
  decide +kernel
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 2) c1087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1087tl c1087tr (by decide +kernel) c1087tl_closed c1087tr_closed
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 10539437217
noncomputable def c1088tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333433cd00334fff0003c4f0cd3f3c03f303c3c3f030000c030300ccc0f3f0
noncomputable def c1088tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3c0f0f0003c00c30330c030f030f83f320c0f80c32000c8f0320ccc80303
noncomputable def c1088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1088tl c1088tr
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1088t⟩
theorem c1088tl_closed : every (GhostNGram.checkLocal c1088M c1088S 2) c1088tl.values = true := by
  decide +kernel
theorem c1088tr_closed : every (GhostNGram.checkLocal c1088M c1088S 2) c1088tr.values = true := by
  decide +kernel
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 2) c1088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1088tl c1088tr (by decide +kernel) c1088tl_closed c1088tr_closed
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 10667437217
noncomputable def c1089tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f0fccc03f30ffcc3fc30000c3f030030c03330
noncomputable def c1089tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccdfffc000f13c337f3f03f3c3fcf03cfc0fff0
noncomputable def c1089tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258288) c1089tll c1089tlr
noncomputable def c1089trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf332030c8fc320ccc8ffcd0cf34f3cd0ff34f032
noncomputable def c1089trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c330f03c3c3c3e3fcc8303e030f80303
noncomputable def c1089tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c1089trl c1089trr
noncomputable def c1089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c1089tl c1089tr
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1089t⟩
theorem c1089tll_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089tll.values = true := by
  decide +kernel
theorem c1089tlr_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089tlr.values = true := by
  decide +kernel
theorem c1089tl_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258288) c1089tll c1089tlr (by decide +kernel) c1089tll_closed c1089tlr_closed
theorem c1089trl_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089trl.values = true := by
  decide +kernel
theorem c1089trr_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089trr.values = true := by
  decide +kernel
theorem c1089tr_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c1089trl c1089trr (by decide +kernel) c1089trl_closed c1089trr_closed
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c1089tl c1089tr (by decide +kernel) c1089tl_closed c1089tr_closed
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 10731437217
noncomputable def c1090tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf13c334f3f03ffc00c310fcc0f0f0000c3f0300ccc0fcf0
noncomputable def c1090tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f03c3c303e030f80303030c833320cf343fcd3c0c83f32
noncomputable def c1090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1090tl c1090tr
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1090t⟩
theorem c1090tl_closed : every (GhostNGram.checkLocal c1090M c1090S 2) c1090tl.values = true := by
  decide +kernel
theorem c1090tr_closed : every (GhostNGram.checkLocal c1090M c1090S 2) c1090tr.values = true := by
  decide +kernel
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 2) c1090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1090tl c1090tr (by decide +kernel) c1090tl_closed c1090tr_closed
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 10795437217
noncomputable def c1091tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cd03334f3f03ffc000f10fcc0f0f0000c3f0300ccc0fcf0
noncomputable def c1091tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c0c3e00c0c330f0ccc83f320ff34f032030c8303e
noncomputable def c1091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1091tl c1091tr
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1091t⟩
theorem c1091tl_closed : every (GhostNGram.checkLocal c1091M c1091S 2) c1091tl.values = true := by
  decide +kernel
theorem c1091tr_closed : every (GhostNGram.checkLocal c1091M c1091S 2) c1091tr.values = true := by
  decide +kernel
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 2) c1091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1091tl c1091tr (by decide +kernel) c1091tl_closed c1091tr_closed
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 10859437217
noncomputable def c1092tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f00fcc3ff303c3c03330000c3f030ff0c3f330
noncomputable def c1092tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfccd003c4f0cd03334fff0ff3c0f3f0fcfc3fff0
noncomputable def c1092tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64752) c1092tll c1092tlr
noncomputable def c1092trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f323f0c833323ccc8f0323cf343fcd3ff340c32
noncomputable def c1092trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f00c0c330f03c3c00030c0f80c3e0f0f80c03
noncomputable def c1092tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65330) c1092trl c1092trr
noncomputable def c1092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1092tl c1092tr
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1092t⟩
theorem c1092tll_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092tll.values = true := by
  decide +kernel
theorem c1092tlr_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092tlr.values = true := by
  decide +kernel
theorem c1092tl_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64752) c1092tll c1092tlr (by decide +kernel) c1092tll_closed c1092tlr_closed
theorem c1092trl_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092trl.values = true := by
  decide +kernel
theorem c1092trr_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092trr.values = true := by
  decide +kernel
theorem c1092tr_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65330) c1092trl c1092trr (by decide +kernel) c1092trl_closed c1092trr_closed
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1092tl c1092tr (by decide +kernel) c1092tl_closed c1092tr_closed
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 10987437217
noncomputable def c1093tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c4f0cd0ffc033f03cfc0fff00f3c030f03c3c03330000c3f0300fcc0fcf0
noncomputable def c1093tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3c0f0f00ccc303e030f80f330ccc8f032030c80fcd00f3433cd0ff343f32
noncomputable def c1093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1093tl c1093tr
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1093t⟩
theorem c1093tl_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093tl.values = true := by
  decide +kernel
theorem c1093tr_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093tr.values = true := by
  decide +kernel
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1093tl c1093tr (by decide +kernel) c1093tl_closed c1093tr_closed
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 11179437217
noncomputable def c1094tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f0fc3c0fcf0ff3c03f30000c3f0300ccc0f0f0
noncomputable def c1094tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3433cd3cf34f0cd3ffc3fff0003c40ccd
noncomputable def c1094tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c1094tll c1094tlr
noncomputable def c1094trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3e3fcc8303e030f8f3323c0c80c320ccc83f32
noncomputable def c1094trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc3c0f0f0fc3c330f0c3cc3cf33c03cf30f
noncomputable def c1094tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c1094trl c1094trr
noncomputable def c1094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c1094tl c1094tr
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1094t⟩
theorem c1094tll_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094tll.values = true := by
  decide +kernel
theorem c1094tlr_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094tlr.values = true := by
  decide +kernel
theorem c1094tl_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c1094tll c1094tlr (by decide +kernel) c1094tll_closed c1094tlr_closed
theorem c1094trl_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094trl.values = true := by
  decide +kernel
theorem c1094trr_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094trr.values = true := by
  decide +kernel
theorem c1094tr_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c1094trl c1094trr (by decide +kernel) c1094trl_closed c1094trr_closed
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c1094tl c1094tr (by decide +kernel) c1094tl_closed c1094tr_closed
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 11499437217
noncomputable def c1095tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333433cd3ffc000f13c334f0f03f3c03330000c3f0300fcc0f3f0
noncomputable def c1095tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c0f0f033cc03f303fcc303e030f833323c0c80c320fcc80333
noncomputable def c1095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1095tl c1095tr
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1095t⟩
theorem c1095tl_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095tl.values = true := by
  decide +kernel
theorem c1095tr_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095tr.values = true := by
  decide +kernel
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1095tl c1095tr (by decide +kernel) c1095tl_closed c1095tr_closed
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 11627437217
noncomputable def c1096tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c4f0cdff3c3f3f0fffc3f330ffcc00c30000c3f030ff0c3f0f0
noncomputable def c1096tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c3f0f0f0f800030303cf3323fcc8f0323cf34ffcd3f0c8303e
noncomputable def c1096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c1096tl c1096tr
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1096t⟩
theorem c1096tl_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096tl.values = true := by
  decide +kernel
theorem c1096tr_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096tr.values = true := by
  decide +kernel
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c1096tl c1096tr (by decide +kernel) c1096tl_closed c1096tr_closed
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 11947437217
noncomputable def c1097tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c334fccdfcfc3fff0003c7ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c1097tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0fc3c3c3e0000c0c0f3ccc8ff323ff34f0323f0c8303e
noncomputable def c1097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1097tl c1097tr
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1097t⟩
theorem c1097tl_closed : every (GhostNGram.checkLocal c1097M c1097S 2) c1097tl.values = true := by
  decide +kernel
theorem c1097tr_closed : every (GhostNGram.checkLocal c1097M c1097S 2) c1097tr.values = true := by
  decide +kernel
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 2) c1097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1097tl c1097tr (by decide +kernel) c1097tl_closed c1097tr_closed
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 12011437217
noncomputable def c1098tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc0f330fccc0fc30000c0f030fc0c3fc30
noncomputable def c1098tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33400f10c337fff0fc3c3fcf0fcfc00031
noncomputable def c1098tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261936) c1098tll c1098tlr
noncomputable def c1098trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc83c323f0c830323f334f3cd3ff34f032
noncomputable def c1098trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c030f0cc3c0c030c0f83c3e0000c0c0f
noncomputable def c1098tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65330) c1098trl c1098trr
noncomputable def c1098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c1098tl c1098tr
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1098t⟩
theorem c1098tll_closed : every (GhostNGram.checkLocal c1098M c1098S 2) c1098tll.values = true := by
  decide +kernel
theorem c1098tlr_closed : every (GhostNGram.checkLocal c1098M c1098S 2) c1098tlr.values = true := by
  decide +kernel
theorem c1098tl_closed : every (GhostNGram.checkLocal c1098M c1098S 2) c1098tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261936) c1098tll c1098tlr (by decide +kernel) c1098tll_closed c1098tlr_closed
theorem c1098trl_closed : every (GhostNGram.checkLocal c1098M c1098S 2) c1098trl.values = true := by
  decide +kernel
theorem c1098trr_closed : every (GhostNGram.checkLocal c1098M c1098S 2) c1098trr.values = true := by
  decide +kernel
theorem c1098tr_closed : every (GhostNGram.checkLocal c1098M c1098S 2) c1098tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65330) c1098trl c1098trr (by decide +kernel) c1098trl_closed c1098trr_closed
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 2) c1098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c1098tl c1098tr (by decide +kernel) c1098tl_closed c1098tr_closed
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 12075437217
noncomputable def c1099tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c33400f100337f3f0fc3c3fcf0fffc03f300ccc3f3300f0c000300c0c3f030ff0c3ff30
noncomputable def c1099tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3c0c0f0cc3c00030c0f83c3e00c0cf332030c8fc32000c8fccd3cf34ffcd3c0c8ff32
noncomputable def c1099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1099tl c1099tr
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1099t⟩
theorem c1099tl_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099tl.values = true := by
  decide +kernel
theorem c1099tr_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099tr.values = true := by
  decide +kernel
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1099tl c1099tr (by decide +kernel) c1099tl_closed c1099tr_closed
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 12331437217
noncomputable def c1100tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf13c3343031fcfc3fff00f0c7ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c1100tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c3f0f0f0f800330303cf3323fcc8f0323cf34ffcd3f0c8303e
noncomputable def c1100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c1100tl c1100tr
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1100t⟩
theorem c1100tl_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100tl.values = true := by
  decide +kernel
theorem c1100tr_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100tr.values = true := by
  decide +kernel
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c1100tl c1100tr (by decide +kernel) c1100tl_closed c1100tr_closed
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 12395437217
noncomputable def c1101tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c3f3303fcc3ff303f0c3fc30000c0f030fc0c0f330
noncomputable def c1101tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33400f10c334f0cdfcfc0fff03f3c3fcf03cfc3fff0
noncomputable def c1101tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258288) c1101tll c1101tlr
noncomputable def c1101trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc83c323f0c833323ff3430320cf34f3cd0ff34f032
noncomputable def c1101trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c030f0cc3c0f0f000cc0c333fcc8303e0f0f80c0f
noncomputable def c1101tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c1101trl c1101trr
noncomputable def c1101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c1101tl c1101tr
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1101t⟩
theorem c1101tll_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tll.values = true := by
  decide +kernel
theorem c1101tlr_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tlr.values = true := by
  decide +kernel
theorem c1101tl_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258288) c1101tll c1101tlr (by decide +kernel) c1101tll_closed c1101tlr_closed
theorem c1101trl_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101trl.values = true := by
  decide +kernel
theorem c1101trr_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101trr.values = true := by
  decide +kernel
theorem c1101tr_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c1101trl c1101trr (by decide +kernel) c1101trl_closed c1101trr_closed
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c1101tl c1101tr (by decide +kernel) c1101tl_closed c1101tr_closed
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 12587437217
noncomputable def c1102tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5580003822ae75755d74ab9ba1575d0156000dc7400000032810000c48ca04ab98dd575d5cee3742b0173bbaaeac05cef0abab00000418918000000000600ab380001805cee01bab0173bd5d0ac0
noncomputable def c1102tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x156eaba13c055c2ae84f000a01ba0bc0000dd06170000e84185c002d5d082f0000e83120cab9d5d0bb22ae6e842ec8055c20c9a6000b0625638055ba0c9a62ae63742ec8000420c483
noncomputable def c1102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090062) c1102tl c1102tr
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x1d0ad5d51baae842ae80dd0855ceab8037420c741906240018000), (unpackWindows 4 3 5 0x2ae602ac0028000), c1102t⟩
theorem c1102tl_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102tl.values = true := by
  decide +kernel
theorem c1102tr_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102tr.values = true := by
  decide +kernel
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090062) c1102tl c1102tr (by decide +kernel) c1102tl_closed c1102tr_closed
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 12651437217
noncomputable def c1103tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c334fccdfcfc3fff0003c7ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c1103tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0fc3c3c3e000cc0c0f3ccc8ff323ff34f0323f0c8303e
noncomputable def c1103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1103tl c1103tr
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1103t⟩
theorem c1103tl_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103tl.values = true := by
  decide +kernel
theorem c1103tr_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103tr.values = true := by
  decide +kernel
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1103tl c1103tr (by decide +kernel) c1103tl_closed c1103tr_closed
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 14187437217
noncomputable def c1104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd0f343f1ffc00f13337cf00fc00f000c3c3033c0ff0
noncomputable def c1104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ffff83030cfccfef3f8c3eff37c32f0f8ffe
noncomputable def c1104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1104tl c1104tr
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1104t⟩
theorem c1104tl_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104tl.values = true := by
  decide +kernel
theorem c1104tr_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104tr.values = true := by
  decide +kernel
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1104tl c1104tr (by decide +kernel) c1104tl_closed c1104tr_closed
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
noncomputable def c1105M : Machine 4 := unpackMachine4 14251437217
noncomputable def c1105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf34fcd0fc4ccdf334ff0ffc0cf000c3c30f3c00f1
noncomputable def c1105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcffffe0c0c33f33fbcfef0c8c3ef0f8ffe
noncomputable def c1105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1105tl c1105tr
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1105t⟩
theorem c1105tl_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105tl.values = true := by
  decide +kernel
theorem c1105tr_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105tr.values = true := by
  decide +kernel
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1105tl c1105tr (by decide +kernel) c1105tl_closed c1105tr_closed
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 14507437217
noncomputable def c1106tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfffc000f10ffc0f3f0fcfc0fff03f3c3ff303c3c00c30000c3f030ff0c033f0
noncomputable def c1106tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfc3f3f03c0c303e0f0f8333f3f0c8ffcd3c0c80fcd3f33433cd0ff34ff32
noncomputable def c1106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1106tl c1106tr
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1106t⟩
theorem c1106tl_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106tl.values = true := by
  decide +kernel
theorem c1106tr_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106tr.values = true := by
  decide +kernel
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1106tl c1106tr (by decide +kernel) c1106tl_closed c1106tr_closed
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 14571437217
noncomputable def c1107tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10ffc0fff0030c433f0000c3f0303c3c0f3f0
noncomputable def c1107tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f0c0f80f030ccfcf0320cf340fcd0ff343f32
noncomputable def c1107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1107tl c1107tr
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c1107t⟩
theorem c1107tl_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tl.values = true := by
  decide +kernel
theorem c1107tr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tr.values = true := by
  decide +kernel
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1107tl c1107tr (by decide +kernel) c1107tl_closed c1107tr_closed
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
noncomputable def c1108M : Machine 4 := unpackMachine4 14635437217
noncomputable def c1108tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c33433f00ffc000f10fcc0f0f0000c3f0300ccc0fcf0
noncomputable def c1108tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f00c0c0f030ccfc0c320cf340fcd3c0c8303e
noncomputable def c1108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1108tl c1108tr
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1108t⟩
theorem c1108tl_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108tl.values = true := by
  decide +kernel
theorem c1108tr_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108tr.values = true := by
  decide +kernel
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1108tl c1108tr (by decide +kernel) c1108tl_closed c1108tr_closed
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
noncomputable def c1109M : Machine 4 := unpackMachine4 14891437217
noncomputable def c1109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf3340f133c4ff1f3c0ff000c3c3033c3ff0
noncomputable def c1109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcffffe0ccc33f30fbc3e3f37fcdf0cbcfe
noncomputable def c1109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1109tl c1109tr
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1109t⟩
theorem c1109tl_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109tl.values = true := by
  decide +kernel
theorem c1109tr_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109tr.values = true := by
  decide +kernel
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1109tl c1109tr (by decide +kernel) c1109tl_closed c1109tr_closed
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
noncomputable def c1110M : Machine 4 := unpackMachine4 15339437217
noncomputable def c1110tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cd0ffc000f13c334fcf0000c3f0303c3c033f0
noncomputable def c1110tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc0ff30ccfc0cf33c0c8303e03ccc03f3
noncomputable def c1110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1110tl c1110tr
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1110t⟩
theorem c1110tl_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110tl.values = true := by
  decide +kernel
theorem c1110tr_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110tr.values = true := by
  decide +kernel
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1110tl c1110tr (by decide +kernel) c1110tl_closed c1110tr_closed
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
noncomputable def c1111M : Machine 4 := unpackMachine4 15403437217
noncomputable def c1111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3ef0c8c3e0cffcf133340f100c3c3033c7ccd
noncomputable def c1111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1111t⟩
theorem c1111t_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111t.values = true := by
  decide +kernel
noncomputable def c1111 : VerifiedNonhalting4 := ⟨c1111M,
  GhostNGram.check_neverHalts c1111M c1111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1111t_closed)⟩
noncomputable def c1112M : Machine 4 := unpackMachine4 16683437237
noncomputable def c1112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334cf1f3c7c0c00c3030f0c00f1
noncomputable def c1112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ef0c8cf2f3cbc3e
noncomputable def c1112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1112tl c1112tr
noncomputable def c1112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1112t⟩
theorem c1112tl_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112tl.values = true := by
  decide +kernel
theorem c1112tr_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112tr.values = true := by
  decide +kernel
theorem c1112t_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1112tl c1112tr (by decide +kernel) c1112tl_closed c1112tr_closed
noncomputable def c1112 : VerifiedNonhalting4 := ⟨c1112M,
  GhostNGram.check_neverHalts c1112M c1112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1112t_closed)⟩
noncomputable def c1113M : Machine 4 := unpackMachine4 16683437257
noncomputable def c1113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370f1333703100c3c30f0300f1
noncomputable def c1113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cfcc3ef0c8cf2f3c833f
noncomputable def c1113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1113tl c1113tr
noncomputable def c1113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1113t⟩
theorem c1113tl_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113tl.values = true := by
  decide +kernel
theorem c1113tr_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113tr.values = true := by
  decide +kernel
theorem c1113t_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1113tl c1113tr (by decide +kernel) c1113tl_closed c1113tr_closed
noncomputable def c1113 : VerifiedNonhalting4 := ⟨c1113M,
  GhostNGram.check_neverHalts c1113M c1113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1113t_closed)⟩
noncomputable def c1114M : Machine 4 := unpackMachine4 16683437337
noncomputable def c1114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3ff3cbc3233c8c3e3337c0c03c400c00c3c303033ccd
noncomputable def c1114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1114t⟩
theorem c1114t_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114t.values = true := by
  decide +kernel
noncomputable def c1114 : VerifiedNonhalting4 := ⟨c1114M,
  GhostNGram.check_neverHalts c1114M c1114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1114t_closed)⟩
noncomputable def c1115M : Machine 4 := unpackMachine4 16683437357
noncomputable def c1115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f034ccdf3340f100c3c30f030c0d
noncomputable def c1115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc03f33cbcf230f8c3f
noncomputable def c1115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1115tl c1115tr
noncomputable def c1115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1115t⟩
theorem c1115tl_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115tl.values = true := by
  decide +kernel
theorem c1115tr_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115tr.values = true := by
  decide +kernel
theorem c1115t_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1115tl c1115tr (by decide +kernel) c1115tl_closed c1115tr_closed
noncomputable def c1115 : VerifiedNonhalting4 := ⟨c1115M,
  GhostNGram.check_neverHalts c1115M c1115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1115t_closed)⟩
noncomputable def c1116M : Machine 4 := unpackMachine4 16683437377
noncomputable def c1116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0fbcf230f833ff0c8ccdf337c0c00c3c3003c4cf2
noncomputable def c1116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1116t⟩
theorem c1116t_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116t.values = true := by
  decide +kernel
noncomputable def c1116 : VerifiedNonhalting4 := ⟨c1116M,
  GhostNGram.check_neverHalts c1116M c1116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1116t_closed)⟩
noncomputable def c1117M : Machine 4 := unpackMachine4 16683437397
noncomputable def c1117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f30ffcf230fbc3ff0c8ccdf337c0c00c3c3003c4cf2
noncomputable def c1117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1117t⟩
theorem c1117t_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117t.values = true := by
  decide +kernel
noncomputable def c1117 : VerifiedNonhalting4 := ⟨c1117M,
  GhostNGram.check_neverHalts c1117M c1117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1117t_closed)⟩
noncomputable def c1118M : Machine 4 := unpackMachine4 16683437437
noncomputable def c1118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfcc3e33cbcf20cfcccdf337c3c00c3c3003c7c32
noncomputable def c1118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1118t⟩
theorem c1118t_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118t.values = true := by
  decide +kernel
noncomputable def c1118 : VerifiedNonhalting4 := ⟨c1118M,
  GhostNGram.check_neverHalts c1118M c1118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1118t_closed)⟩
noncomputable def c1119M : Machine 4 := unpackMachine4 16683437457
noncomputable def c1119t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f30f8cf2f3c833ff3340f13337c3c00c3c30f0c7c32
noncomputable def c1119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1119t⟩
theorem c1119t_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119t.values = true := by
  decide +kernel
noncomputable def c1119 : VerifiedNonhalting4 := ⟨c1119M,
  GhostNGram.check_neverHalts c1119M c1119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1119t_closed)⟩
noncomputable def c1120M : Machine 4 := unpackMachine4 16683437477
noncomputable def c1120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfcc3e33cbcf20cfcccdf337c3c00c3c3003c7c32
noncomputable def c1120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1120t⟩
theorem c1120t_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120t.values = true := by
  decide +kernel
noncomputable def c1120 : VerifiedNonhalting4 := ⟨c1120M,
  GhostNGram.check_neverHalts c1120M c1120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1120t_closed)⟩
noncomputable def c1121M : Machine 4 := unpackMachine4 16683437537
noncomputable def c1121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccdf3340f13ff3ffc0fc4cfcf3f03f000c3c30f0f03fc
noncomputable def c1121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffffef3f8ffe0cfcc3ef0f8ff233cbcf2ffc8cfe
noncomputable def c1121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1121tl c1121tr
noncomputable def c1121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1121t⟩
theorem c1121tl_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121tl.values = true := by
  decide +kernel
theorem c1121tr_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121tr.values = true := by
  decide +kernel
theorem c1121t_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1121tl c1121tr (by decide +kernel) c1121tl_closed c1121tr_closed
noncomputable def c1121 : VerifiedNonhalting4 := ⟨c1121M,
  GhostNGram.check_neverHalts c1121M c1121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1121t_closed)⟩
noncomputable def c1122M : Machine 4 := unpackMachine4 16683437557
noncomputable def c1122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfcc3e33cbcf20cfcccdf337c3c00c3c3003c7c32
noncomputable def c1122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1122t⟩
theorem c1122t_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122t.values = true := by
  decide +kernel
noncomputable def c1122 : VerifiedNonhalting4 := ⟨c1122M,
  GhostNGram.check_neverHalts c1122M c1122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1122t_closed)⟩
noncomputable def c1123M : Machine 4 := unpackMachine4 16683437577
noncomputable def c1123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfccfe30fbc3ef3f8cf2f337c3203c4030f0c3c3c3337cf2
noncomputable def c1123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1123t⟩
theorem c1123t_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123t.values = true := by
  decide +kernel
noncomputable def c1123 : VerifiedNonhalting4 := ⟨c1123M,
  GhostNGram.check_neverHalts c1123M c1123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1123t_closed)⟩
noncomputable def c1124M : Machine 4 := unpackMachine4 16683437597
noncomputable def c1124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fff3f33fc33f30fbc3e3cfccf2f337c3203c4030f0c3c3c3337cf2
noncomputable def c1124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1124t⟩
theorem c1124t_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124t.values = true := by
  decide +kernel
noncomputable def c1124 : VerifiedNonhalting4 := ⟨c1124M,
  GhostNGram.check_neverHalts c1124M c1124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1124t_closed)⟩
noncomputable def c1125M : Machine 4 := unpackMachine4 18091437217
noncomputable def c1125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c034ccdf3340f100c3c30c0c70f1
noncomputable def c1125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfccc330f8c03f00fcc3
noncomputable def c1125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1125tl c1125tr
noncomputable def c1125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1125t⟩
theorem c1125tl_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125tl.values = true := by
  decide +kernel
theorem c1125tr_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125tr.values = true := by
  decide +kernel
theorem c1125t_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1125tl c1125tr (by decide +kernel) c1125tl_closed c1125tr_closed
noncomputable def c1125 : VerifiedNonhalting4 := ⟨c1125M,
  GhostNGram.check_neverHalts c1125M c1125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1125t_closed)⟩
noncomputable def c1126M : Machine 4 := unpackMachine4 18155437217
noncomputable def c1126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cffcc330f8cc30cffc32f334c32c3c4030f0c00f1333703e
noncomputable def c1126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1126t⟩
theorem c1126t_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126t.values = true := by
  decide +kernel
noncomputable def c1126 : VerifiedNonhalting4 := ⟨c1126M,
  GhostNGram.check_neverHalts c1126M c1126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1126t_closed)⟩
noncomputable def c1127M : Machine 4 := unpackMachine4 18411437217
noncomputable def c1127tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0f0ff3c3f3303fcc3ff303f0c3fc30000c0f030fc0c0f330
noncomputable def c1127tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ccd3f3343f0d0c334f0cd03034030dfffc00031003c4330d
noncomputable def c1127tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c1127tll c1127tlr
noncomputable def c1127trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30300cff320c0f83c3e0f0c8fc323ff3430323c0c8f332
noncomputable def c1127trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f0fcfcffc3030fc033f0f30cfcc30fc0c30c33c30cf3c3
noncomputable def c1127tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13059) c1127trl c1127trr
noncomputable def c1127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1127tl c1127tr
noncomputable def c1127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1127t⟩
theorem c1127tll_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127tll.values = true := by
  decide +kernel
theorem c1127tlr_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127tlr.values = true := by
  decide +kernel
theorem c1127tl_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c1127tll c1127tlr (by decide +kernel) c1127tll_closed c1127tlr_closed
theorem c1127trl_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127trl.values = true := by
  decide +kernel
theorem c1127trr_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127trr.values = true := by
  decide +kernel
theorem c1127tr_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13059) c1127trl c1127trr (by decide +kernel) c1127trl_closed c1127trr_closed
theorem c1127t_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1127tl c1127tr (by decide +kernel) c1127tl_closed c1127tr_closed
noncomputable def c1127 : VerifiedNonhalting4 := ⟨c1127M,
  GhostNGram.check_neverHalts c1127M c1127S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1127t_closed)⟩
noncomputable def c1128M : Machine 4 := unpackMachine4 18731437217
noncomputable def c1128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8ccdf3340f100c3c30f0c7c0d
noncomputable def c1128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ff0cccf3f3cfc3f
noncomputable def c1128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1128tl c1128tr
noncomputable def c1128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1128t⟩
theorem c1128tl_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128tl.values = true := by
  decide +kernel
theorem c1128tr_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128tr.values = true := by
  decide +kernel
theorem c1128t_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1128tl c1128tr (by decide +kernel) c1128tl_closed c1128tr_closed
noncomputable def c1128 : VerifiedNonhalting4 := ⟨c1128M,
  GhostNGram.check_neverHalts c1128M c1128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1128t_closed)⟩
noncomputable def c1129M : Machine 4 := unpackMachine4 18795437217
noncomputable def c1129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffcf3f0f8cf30cffccdf0c80f100c3c303334c3e
noncomputable def c1129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1129t⟩
theorem c1129t_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129t.values = true := by
  decide +kernel
noncomputable def c1129 : VerifiedNonhalting4 := ⟨c1129M,
  GhostNGram.check_neverHalts c1129M c1129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1129t_closed)⟩
noncomputable def c1130M : Machine 4 := unpackMachine4 19115437217
noncomputable def c1130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfef0c8c3ef0f8ccd00c3c3003c7ccd
noncomputable def c1130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccf30ff8ffefffbcf3
noncomputable def c1130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1130tl c1130tr
noncomputable def c1130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1130t⟩
theorem c1130tl_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130tl.values = true := by
  decide +kernel
theorem c1130tr_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130tr.values = true := by
  decide +kernel
theorem c1130t_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1130tl c1130tr (by decide +kernel) c1130tl_closed c1130tr_closed
noncomputable def c1130 : VerifiedNonhalting4 := ⟨c1130M,
  GhostNGram.check_neverHalts c1130M c1130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1130t_closed)⟩
noncomputable def c1131M : Machine 4 := unpackMachine4 20523437237
noncomputable def c1131tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0c33030c30c3300f0000c3f030003c0030c
noncomputable def c1131tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4fcccff3303cccc3330ccccf33333ccc
noncomputable def c1131tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3276) c1131tll c1131tlr
noncomputable def c1131tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfccff333f3ccff30fe3c0f830fe0ccfff032fc334f032f0fc403f1c0fc4c3f13c334303e
noncomputable def c1131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1131tl c1131tr
noncomputable def c1131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1131t⟩
theorem c1131tll_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tll.values = true := by
  decide +kernel
theorem c1131tlr_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tlr.values = true := by
  decide +kernel
theorem c1131tl_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3276) c1131tll c1131tlr (by decide +kernel) c1131tll_closed c1131tlr_closed
theorem c1131tr_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tr.values = true := by
  decide +kernel
theorem c1131t_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1131tl c1131tr (by decide +kernel) c1131tl_closed c1131tr_closed
noncomputable def c1131 : VerifiedNonhalting4 := ⟨c1131M,
  GhostNGram.check_neverHalts c1131M c1131S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1131t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part177
