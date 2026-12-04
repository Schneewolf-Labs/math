import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c5018M : Machine 4 := unpackMachine4 18648671217
noncomputable def c5018tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30dc03c4030dc0c37f031000c3f0303c0c400f1
noncomputable def c5018tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03cbf0cd003cbf30d0cc37330d3cc34f0cd
noncomputable def c5018tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c5018tll c5018tlr
noncomputable def c5018trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc33bc00e0c338c3f2f03c803f2c0fcbc3f2
noncomputable def c5018trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3fcf03f0c3fc303ffc338f033fc0cf303f
noncomputable def c5018tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c5018trl c5018trr
noncomputable def c5018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c5018tl c5018tr
noncomputable def c5018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c5018t⟩
theorem c5018tll_closed : every (GhostNGram.checkLocal c5018M c5018S 2) c5018tll.values = true := by
  decide +kernel
theorem c5018tlr_closed : every (GhostNGram.checkLocal c5018M c5018S 2) c5018tlr.values = true := by
  decide +kernel
theorem c5018tl_closed : every (GhostNGram.checkLocal c5018M c5018S 2) c5018tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c5018tll c5018tlr (by decide +kernel) c5018tll_closed c5018tlr_closed
theorem c5018trl_closed : every (GhostNGram.checkLocal c5018M c5018S 2) c5018trl.values = true := by
  decide +kernel
theorem c5018trr_closed : every (GhostNGram.checkLocal c5018M c5018S 2) c5018trr.values = true := by
  decide +kernel
theorem c5018tr_closed : every (GhostNGram.checkLocal c5018M c5018S 2) c5018tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c5018trl c5018trr (by decide +kernel) c5018trl_closed c5018trr_closed
theorem c5018t_closed : every (GhostNGram.checkLocal c5018M c5018S 2) c5018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c5018tl c5018tr (by decide +kernel) c5018tl_closed c5018tr_closed
noncomputable def c5018 : VerifiedNonhalting4 := ⟨c5018M,
  GhostNGram.check_neverHalts c5018M c5018S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5018t_closed)⟩
noncomputable def c5019M : Machine 4 := unpackMachine4 18651871217
noncomputable def c5019t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fccff0fcb00ef0cfccd30c80f100c3c303337c32
noncomputable def c5019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5019t⟩
theorem c5019t_closed : every (GhostNGram.checkLocal c5019M c5019S 1) c5019t.values = true := by
  decide +kernel
noncomputable def c5019 : VerifiedNonhalting4 := ⟨c5019M,
  GhostNGram.check_neverHalts c5019M c5019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5019t_closed)⟩
noncomputable def c5020M : Machine 4 := unpackMachine4 18655071217
noncomputable def c5020t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f33ff00e30cfc333337ccd00c3c3003c43f2
noncomputable def c5020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5020t⟩
theorem c5020t_closed : every (GhostNGram.checkLocal c5020M c5020S 1) c5020t.values = true := by
  decide +kernel
noncomputable def c5020 : VerifiedNonhalting4 := ⟨c5020M,
  GhostNGram.check_neverHalts c5020M c5020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5020t_closed)⟩
noncomputable def c5021M : Machine 4 := unpackMachine4 18661471217
noncomputable def c5021tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03370cd33340f100c0c30f0c30f1
noncomputable def c5021tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cfc3f33fc03ecfc8ff2ffcb03e
noncomputable def c5021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5021tl c5021tr
noncomputable def c5021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5021t⟩
theorem c5021tl_closed : every (GhostNGram.checkLocal c5021M c5021S 1) c5021tl.values = true := by
  decide +kernel
theorem c5021tr_closed : every (GhostNGram.checkLocal c5021M c5021S 1) c5021tr.values = true := by
  decide +kernel
theorem c5021t_closed : every (GhostNGram.checkLocal c5021M c5021S 1) c5021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5021tl c5021tr (by decide +kernel) c5021tl_closed c5021tr_closed
noncomputable def c5021 : VerifiedNonhalting4 := ⟨c5021M,
  GhostNGram.check_neverHalts c5021M c5021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5021t_closed)⟩
noncomputable def c5022M : Machine 4 := unpackMachine4 18664671217
noncomputable def c5022tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8ccdf33703203c70f100c3c3030c4c0d
noncomputable def c5022tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc33f0fccff03fb0fe3fcbff2c0f8c33
noncomputable def c5022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5022tl c5022tr
noncomputable def c5022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5022t⟩
theorem c5022tl_closed : every (GhostNGram.checkLocal c5022M c5022S 1) c5022tl.values = true := by
  decide +kernel
theorem c5022tr_closed : every (GhostNGram.checkLocal c5022M c5022S 1) c5022tr.values = true := by
  decide +kernel
theorem c5022t_closed : every (GhostNGram.checkLocal c5022M c5022S 1) c5022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5022tl c5022tr (by decide +kernel) c5022tl_closed c5022tr_closed
noncomputable def c5022 : VerifiedNonhalting4 := ⟨c5022M,
  GhostNGram.check_neverHalts c5022M c5022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5022t_closed)⟩
noncomputable def c5023M : Machine 4 := unpackMachine4 18667871217
noncomputable def c5023t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ff03e3fcbff2f0cc3f2f334c32c3c4030f0c00f133373f2
noncomputable def c5023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5023t⟩
theorem c5023t_closed : every (GhostNGram.checkLocal c5023M c5023S 1) c5023t.values = true := by
  decide +kernel
noncomputable def c5023 : VerifiedNonhalting4 := ⟨c5023M,
  GhostNGram.check_neverHalts c5023M c5023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5023t_closed)⟩
noncomputable def c5024M : Machine 4 := unpackMachine4 18671071217
noncomputable def c5024t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33fcc33ffcb03ef0cf3f2f3343f2c3c4030f0c00f13334ff2
noncomputable def c5024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5024t⟩
theorem c5024t_closed : every (GhostNGram.checkLocal c5024M c5024S 1) c5024t.values = true := by
  decide +kernel
noncomputable def c5024 : VerifiedNonhalting4 := ⟨c5024M,
  GhostNGram.check_neverHalts c5024M c5024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5024t_closed)⟩
noncomputable def c5025M : Machine 4 := unpackMachine4 18677471217
noncomputable def c5025tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cd3f34ccd03c43f1f3343f03fc0cf000c3c30f3c3ff0
noncomputable def c5025tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fc3fecff80fe0fcb03ec3fbc33
noncomputable def c5025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c5025tl c5025tr
noncomputable def c5025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5025t⟩
theorem c5025tl_closed : every (GhostNGram.checkLocal c5025M c5025S 1) c5025tl.values = true := by
  decide +kernel
theorem c5025tr_closed : every (GhostNGram.checkLocal c5025M c5025S 1) c5025tr.values = true := by
  decide +kernel
theorem c5025t_closed : every (GhostNGram.checkLocal c5025M c5025S 1) c5025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c5025tl c5025tr (by decide +kernel) c5025tl_closed c5025tr_closed
noncomputable def c5025 : VerifiedNonhalting4 := ⟨c5025M,
  GhostNGram.check_neverHalts c5025M c5025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5025t_closed)⟩
noncomputable def c5026M : Machine 4 := unpackMachine4 18680671217
noncomputable def c5026tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcdff37ccdffc4ccd0f37cf10fc40f100c3c3033c4ff1
noncomputable def c5026tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfff0cfc3ff3ff3fe3ffb0fec0f80fe0ffbffe
noncomputable def c5026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5026tl c5026tr
noncomputable def c5026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5026t⟩
theorem c5026tl_closed : every (GhostNGram.checkLocal c5026M c5026S 1) c5026tl.values = true := by
  decide +kernel
theorem c5026tr_closed : every (GhostNGram.checkLocal c5026M c5026S 1) c5026tr.values = true := by
  decide +kernel
theorem c5026t_closed : every (GhostNGram.checkLocal c5026M c5026S 1) c5026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5026tl c5026tr (by decide +kernel) c5026tl_closed c5026tr_closed
noncomputable def c5026 : VerifiedNonhalting4 := ⟨c5026M,
  GhostNGram.check_neverHalts c5026M c5026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5026t_closed)⟩
noncomputable def c5027M : Machine 4 := unpackMachine4 18683871217
noncomputable def c5027t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fccff0fcb03ef0cfccd33c80f100c3c303337cf2
noncomputable def c5027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5027t⟩
theorem c5027t_closed : every (GhostNGram.checkLocal c5027M c5027S 1) c5027t.values = true := by
  decide +kernel
noncomputable def c5027 : VerifiedNonhalting4 := ⟨c5027M,
  GhostNGram.check_neverHalts c5027M c5027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5027t_closed)⟩
noncomputable def c5028M : Machine 4 := unpackMachine4 18626279217
noncomputable def c5028t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffc33ffc8c33c0ff3f2f3343f2c3c4030f0c00f13334ff2
noncomputable def c5028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5028t⟩
theorem c5028t_closed : every (GhostNGram.checkLocal c5028M c5028S 1) c5028t.values = true := by
  decide +kernel
noncomputable def c5028 : VerifiedNonhalting4 := ⟨c5028M,
  GhostNGram.check_neverHalts c5028M c5028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5028t_closed)⟩
noncomputable def c5029M : Machine 4 := unpackMachine4 18626295257
noncomputable def c5029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffff20fc8ff2f0ccccd03c70f13c30030f0c030cfc33ccd
noncomputable def c5029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5029t⟩
theorem c5029t_closed : every (GhostNGram.checkLocal c5029M c5029S 1) c5029t.values = true := by
  decide +kernel
noncomputable def c5029 : VerifiedNonhalting4 := ⟨c5029M,
  GhostNGram.check_neverHalts c5029M c5029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5029t_closed)⟩
noncomputable def c5030M : Machine 4 := unpackMachine4 18626295277
noncomputable def c5030tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340f1c3c4ccdcc30f0c00c3c300c33f0c
noncomputable def c5030tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccff3fcbff2c3c83f2cfcbc33
noncomputable def c5030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c5030tl c5030tr
noncomputable def c5030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5030t⟩
theorem c5030tl_closed : every (GhostNGram.checkLocal c5030M c5030S 1) c5030tl.values = true := by
  decide +kernel
theorem c5030tr_closed : every (GhostNGram.checkLocal c5030M c5030S 1) c5030tr.values = true := by
  decide +kernel
theorem c5030t_closed : every (GhostNGram.checkLocal c5030M c5030S 1) c5030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c5030tl c5030tr (by decide +kernel) c5030tl_closed c5030tr_closed
noncomputable def c5030 : VerifiedNonhalting4 := ⟨c5030M,
  GhostNGram.check_neverHalts c5030M c5030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5030t_closed)⟩
noncomputable def c5031M : Machine 4 := unpackMachine4 18626295297
noncomputable def c5031tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x52601d9ea000059faa1c9aa601d9ea22d980767a89aa600014322d9800050c000000006026a480001808b520000602389800050c
noncomputable def c5031tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x149807653c01e367db0d26a9807653c8b6601d94f2389d9f67a89aa767d9ea22d9d9f67a8052767d9ea00788076c34
noncomputable def c5031tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2442092046248) c5031tlll c5031tllr
noncomputable def c5031tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15350003b2501e367d9f8000000032810000fb3ca06389d9f653c9aa767d94f22d9d9f653c052767d94f000059f67d0
noncomputable def c5031tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf168ecfb4d6cd43b3ed369350ecfb4dc4d43b3ed34003becfd45a4d4000ec971350003b253c5a000ec955350ecfb4d
noncomputable def c5031tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1869652966181) c5031tlrl c5031tlrr
noncomputable def c5031tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2442092045628) c5031tll c5031tlr
noncomputable def c5031trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16794e0800a3ecfb4d3c70fb3ed340000065382a4d4fb3ed371353ecfb4d3c703b3ed355353ecfb4d6cd4fb3ed34f16becfb4d
noncomputable def c5031trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x78d9f66bf000e3b3e25c003becf89701e201d9afc078800068f6cd4000120f13500004833c5a000120c0038003897
noncomputable def c5031trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1457336091779) c5031trll c5031trlr
noncomputable def c5031trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x31350ecf9db54d43b3e76db350ecf9dba4d43b3e76cf1680039db6cd4000e76e93500039dbc4d4000e76cf1c00039db
noncomputable def c5031trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa3ecf9eb3c5afb3e76cf1c3ecf9db00283b3e7ae9353ecf9db3c703b3e76d5353ecf9db6cd4fb3e76f1353ecf9db
noncomputable def c5031trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036847479259) c5031trrl c5031trrr
noncomputable def c5031tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1457336105435) c5031trl c5031trr
noncomputable def c5031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2699885389) c5031tl c5031tr
noncomputable def c5031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2cfb00767d9e3b3c0018000), (unpackWindows 14 3 5 0xf1c00148e260a4e2d9cd5301e278b7135526a6cd4a9a80038000), c5031t⟩
theorem c5031tlll_closed : every (GhostNGram.checkLocal c5031M c5031S 2) c5031tlll.values = true := by
  decide +kernel
theorem c5031tllr_closed : every (GhostNGram.checkLocal c5031M c5031S 2) c5031tllr.values = true := by
  decide +kernel
theorem c5031tll_closed : every (GhostNGram.checkLocal c5031M c5031S 2) c5031tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2442092046248) c5031tlll c5031tllr (by decide +kernel) c5031tlll_closed c5031tllr_closed
theorem c5031tlrl_closed : every (GhostNGram.checkLocal c5031M c5031S 2) c5031tlrl.values = true := by
  decide +kernel
theorem c5031tlrr_closed : every (GhostNGram.checkLocal c5031M c5031S 2) c5031tlrr.values = true := by
  decide +kernel
theorem c5031tlr_closed : every (GhostNGram.checkLocal c5031M c5031S 2) c5031tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1869652966181) c5031tlrl c5031tlrr (by decide +kernel) c5031tlrl_closed c5031tlrr_closed
theorem c5031tl_closed : every (GhostNGram.checkLocal c5031M c5031S 2) c5031tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2442092045628) c5031tll c5031tlr (by decide +kernel) c5031tll_closed c5031tlr_closed
theorem c5031trll_closed : every (GhostNGram.checkLocal c5031M c5031S 2) c5031trll.values = true := by
  decide +kernel
theorem c5031trlr_closed : every (GhostNGram.checkLocal c5031M c5031S 2) c5031trlr.values = true := by
  decide +kernel
theorem c5031trl_closed : every (GhostNGram.checkLocal c5031M c5031S 2) c5031trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1457336091779) c5031trll c5031trlr (by decide +kernel) c5031trll_closed c5031trlr_closed
theorem c5031trrl_closed : every (GhostNGram.checkLocal c5031M c5031S 2) c5031trrl.values = true := by
  decide +kernel
theorem c5031trrr_closed : every (GhostNGram.checkLocal c5031M c5031S 2) c5031trrr.values = true := by
  decide +kernel
theorem c5031trr_closed : every (GhostNGram.checkLocal c5031M c5031S 2) c5031trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036847479259) c5031trrl c5031trrr (by decide +kernel) c5031trrl_closed c5031trrr_closed
theorem c5031tr_closed : every (GhostNGram.checkLocal c5031M c5031S 2) c5031tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1457336105435) c5031trl c5031trr (by decide +kernel) c5031trl_closed c5031trr_closed
theorem c5031t_closed : every (GhostNGram.checkLocal c5031M c5031S 2) c5031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2699885389) c5031tl c5031tr (by decide +kernel) c5031tl_closed c5031tr_closed
noncomputable def c5031 : VerifiedNonhalting4 := ⟨c5031M,
  GhostNGram.check_neverHalts c5031M c5031S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5031t_closed)⟩
noncomputable def c5032M : Machine 4 := unpackMachine4 18626295337
noncomputable def c5032tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff300f1fc3030c3c33ccc3033ff00033f3000c3c30f3c3c0c
noncomputable def c5032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33ffc3ffcffcfff3cfc33fccffcdf334fcd0fcbff3
noncomputable def c5032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c5032tl c5032tr
noncomputable def c5032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5032t⟩
theorem c5032tl_closed : every (GhostNGram.checkLocal c5032M c5032S 1) c5032tl.values = true := by
  decide +kernel
theorem c5032tr_closed : every (GhostNGram.checkLocal c5032M c5032S 1) c5032tr.values = true := by
  decide +kernel
theorem c5032t_closed : every (GhostNGram.checkLocal c5032M c5032S 1) c5032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c5032tl c5032tr (by decide +kernel) c5032tl_closed c5032tr_closed
noncomputable def c5032 : VerifiedNonhalting4 := ⟨c5032M,
  GhostNGram.check_neverHalts c5032M c5032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5032t_closed)⟩
noncomputable def c5033M : Machine 4 := unpackMachine4 18626295357
noncomputable def c5033tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c0030c0cf033cf000c3c30fcc3ff0
noncomputable def c5033tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d0034c0df034031fc33cccff300f1
noncomputable def c5033tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c5033tll c5033tlr
noncomputable def c5033trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf30fcbc33fccffcd3337ccd3f340f2
noncomputable def c5033trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f30ffc3f3cfccff
noncomputable def c5033tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c5033trl c5033trr
noncomputable def c5033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c5033tl c5033tr
noncomputable def c5033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5033t⟩
theorem c5033tll_closed : every (GhostNGram.checkLocal c5033M c5033S 1) c5033tll.values = true := by
  decide +kernel
theorem c5033tlr_closed : every (GhostNGram.checkLocal c5033M c5033S 1) c5033tlr.values = true := by
  decide +kernel
theorem c5033tl_closed : every (GhostNGram.checkLocal c5033M c5033S 1) c5033tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c5033tll c5033tlr (by decide +kernel) c5033tll_closed c5033tlr_closed
theorem c5033trl_closed : every (GhostNGram.checkLocal c5033M c5033S 1) c5033trl.values = true := by
  decide +kernel
theorem c5033trr_closed : every (GhostNGram.checkLocal c5033M c5033S 1) c5033trr.values = true := by
  decide +kernel
theorem c5033tr_closed : every (GhostNGram.checkLocal c5033M c5033S 1) c5033tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c5033trl c5033trr (by decide +kernel) c5033trl_closed c5033trr_closed
theorem c5033t_closed : every (GhostNGram.checkLocal c5033M c5033S 1) c5033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c5033tl c5033tr (by decide +kernel) c5033tl_closed c5033tr_closed
noncomputable def c5033 : VerifiedNonhalting4 := ⟨c5033M,
  GhostNGram.check_neverHalts c5033M c5033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5033t_closed)⟩
noncomputable def c5034M : Machine 4 := unpackMachine4 18626295397
noncomputable def c5034tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0cfcc3cf0ffc033000c0c30f0c0f30
noncomputable def c5034tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340cd3337fcc3c33f0cf3300f1
noncomputable def c5034tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c5034tll c5034tlr
noncomputable def c5034trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33ccff33f3ccc33ff343f200cfc33
noncomputable def c5034trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f30ffc3f3cfccff
noncomputable def c5034tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c5034trl c5034trr
noncomputable def c5034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c5034tl c5034tr
noncomputable def c5034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5034t⟩
theorem c5034tll_closed : every (GhostNGram.checkLocal c5034M c5034S 1) c5034tll.values = true := by
  decide +kernel
theorem c5034tlr_closed : every (GhostNGram.checkLocal c5034M c5034S 1) c5034tlr.values = true := by
  decide +kernel
theorem c5034tl_closed : every (GhostNGram.checkLocal c5034M c5034S 1) c5034tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c5034tll c5034tlr (by decide +kernel) c5034tll_closed c5034tlr_closed
theorem c5034trl_closed : every (GhostNGram.checkLocal c5034M c5034S 1) c5034trl.values = true := by
  decide +kernel
theorem c5034trr_closed : every (GhostNGram.checkLocal c5034M c5034S 1) c5034trr.values = true := by
  decide +kernel
theorem c5034tr_closed : every (GhostNGram.checkLocal c5034M c5034S 1) c5034tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c5034trl c5034trr (by decide +kernel) c5034trl_closed c5034trr_closed
theorem c5034t_closed : every (GhostNGram.checkLocal c5034M c5034S 1) c5034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c5034tl c5034tr (by decide +kernel) c5034tl_closed c5034tr_closed
noncomputable def c5034 : VerifiedNonhalting4 := ⟨c5034M,
  GhostNGram.check_neverHalts c5034M c5034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5034t_closed)⟩
noncomputable def c5035M : Machine 4 := unpackMachine4 18626295437
noncomputable def c5035tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf1f3f3ffc3cf3c3c0cf3f3c3fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c5035tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcffff3f0fccfffccc3f2f0ccfcdf3343cdff37cf3
noncomputable def c5035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c5035tl c5035tr
noncomputable def c5035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5035t⟩
theorem c5035tl_closed : every (GhostNGram.checkLocal c5035M c5035S 1) c5035tl.values = true := by
  decide +kernel
theorem c5035tr_closed : every (GhostNGram.checkLocal c5035M c5035S 1) c5035tr.values = true := by
  decide +kernel
theorem c5035t_closed : every (GhostNGram.checkLocal c5035M c5035S 1) c5035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c5035tl c5035tr (by decide +kernel) c5035tl_closed c5035tr_closed
noncomputable def c5035 : VerifiedNonhalting4 := ⟨c5035M,
  GhostNGram.check_neverHalts c5035M c5035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5035t_closed)⟩
noncomputable def c5036M : Machine 4 := unpackMachine4 18626295477
noncomputable def c5036t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccff0fc8cf2f3cbc333337f3c03c433c00c3c303cf3ccd
noncomputable def c5036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5036t⟩
theorem c5036t_closed : every (GhostNGram.checkLocal c5036M c5036S 1) c5036t.values = true := by
  decide +kernel
noncomputable def c5036 : VerifiedNonhalting4 := ⟨c5036M,
  GhostNGram.check_neverHalts c5036M c5036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5036t_closed)⟩
noncomputable def c5037M : Machine 4 := unpackMachine4 18626295497
noncomputable def c5037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfff3cfc3ff0cfccd0fc8cf303c4f3cfcf3c3c00c3c300cf0ccd
noncomputable def c5037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5037t⟩
theorem c5037t_closed : every (GhostNGram.checkLocal c5037M c5037S 1) c5037t.values = true := by
  decide +kernel
noncomputable def c5037 : VerifiedNonhalting4 := ⟨c5037M,
  GhostNGram.check_neverHalts c5037M c5037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5037t_closed)⟩
noncomputable def c5038M : Machine 4 := unpackMachine4 18626295537
noncomputable def c5038tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f03f0ffc00f000c3c30fcc3cf0
noncomputable def c5038tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc3cf3f3c03f3cfc
noncomputable def c5038tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c5038tll c5038tlr
noncomputable def c5038tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3fffcfc3f33fff330fcbc333f343f13337ccdff37cf3
noncomputable def c5038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c5038tl c5038tr
noncomputable def c5038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5038t⟩
theorem c5038tll_closed : every (GhostNGram.checkLocal c5038M c5038S 1) c5038tll.values = true := by
  decide +kernel
theorem c5038tlr_closed : every (GhostNGram.checkLocal c5038M c5038S 1) c5038tlr.values = true := by
  decide +kernel
theorem c5038tl_closed : every (GhostNGram.checkLocal c5038M c5038S 1) c5038tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c5038tll c5038tlr (by decide +kernel) c5038tll_closed c5038tlr_closed
theorem c5038tr_closed : every (GhostNGram.checkLocal c5038M c5038S 1) c5038tr.values = true := by
  decide +kernel
theorem c5038t_closed : every (GhostNGram.checkLocal c5038M c5038S 1) c5038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c5038tl c5038tr (by decide +kernel) c5038tl_closed c5038tr_closed
noncomputable def c5038 : VerifiedNonhalting4 := ⟨c5038M,
  GhostNGram.check_neverHalts c5038M c5038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5038t_closed)⟩
noncomputable def c5039M : Machine 4 := unpackMachine4 18626295557
noncomputable def c5039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c40cdf3f0f3cfcf3ffcf0f3cf0ffc033000c3c30fcc033c
noncomputable def c5039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33ffc3ffcffcfff3cfc33fccffcdf334fcd0fcbff3
noncomputable def c5039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c5039tl c5039tr
noncomputable def c5039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5039t⟩
theorem c5039tl_closed : every (GhostNGram.checkLocal c5039M c5039S 1) c5039tl.values = true := by
  decide +kernel
theorem c5039tr_closed : every (GhostNGram.checkLocal c5039M c5039S 1) c5039tr.values = true := by
  decide +kernel
theorem c5039t_closed : every (GhostNGram.checkLocal c5039M c5039S 1) c5039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c5039tl c5039tr (by decide +kernel) c5039tl_closed c5039tr_closed
noncomputable def c5039 : VerifiedNonhalting4 := ⟨c5039M,
  GhostNGram.check_neverHalts c5039M c5039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5039t_closed)⟩
noncomputable def c5040M : Machine 4 := unpackMachine4 18626295597
noncomputable def c5040tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f34ccdf337ffcfcf3cfc03c433c30f3c3cf3c0030f0c3f30ffc0f3c
noncomputable def c5040tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcfff03fcf3ffcfccff30ffcf3ffcff330fcbc3303cfc3f
noncomputable def c5040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c5040tl c5040tr
noncomputable def c5040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5040t⟩
theorem c5040tl_closed : every (GhostNGram.checkLocal c5040M c5040S 1) c5040tl.values = true := by
  decide +kernel
theorem c5040tr_closed : every (GhostNGram.checkLocal c5040M c5040S 1) c5040tr.values = true := by
  decide +kernel
theorem c5040t_closed : every (GhostNGram.checkLocal c5040M c5040S 1) c5040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c5040tl c5040tr (by decide +kernel) c5040tl_closed c5040tr_closed
noncomputable def c5040 : VerifiedNonhalting4 := ⟨c5040M,
  GhostNGram.check_neverHalts c5040M c5040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5040t_closed)⟩
noncomputable def c5041M : Machine 4 := unpackMachine4 18626303217
noncomputable def c5041tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3d1f4b353b56000e8940768074b2d0000fa5a47400052d228100016b48a0400052d691d3b62fa59f60ed8d9f47d83b623a59f60ed880747d800000000601ab480001803b6347d1f600000003281
noncomputable def c5041tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1dafa5a32c076d2d68cb000f6b49a5c0038003697000f4b49a5c0768e968cb3b56000120c000006538200016914e08076be8fa45000e3a5acd40768e8fa4501db4b3e914076800058f
noncomputable def c5041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1033849653) c5041tl c5041tr
noncomputable def c5041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x52d67d2c3a5acfa51f400e96b4a96952cf7d1e3a3c0018000), (unpackWindows 4 3 5 0x1da76ac0038000), c5041t⟩
theorem c5041tl_closed : every (GhostNGram.checkLocal c5041M c5041S 2) c5041tl.values = true := by
  decide +kernel
theorem c5041tr_closed : every (GhostNGram.checkLocal c5041M c5041S 2) c5041tr.values = true := by
  decide +kernel
theorem c5041t_closed : every (GhostNGram.checkLocal c5041M c5041S 2) c5041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1033849653) c5041tl c5041tr (by decide +kernel) c5041tl_closed c5041tr_closed
noncomputable def c5041 : VerifiedNonhalting4 := ⟨c5041M,
  GhostNGram.check_neverHalts c5041M c5041S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5041t_closed)⟩
noncomputable def c5042M : Machine 4 := unpackMachine4 18632711217
noncomputable def c5042t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33fff0e0c38f0ef0ccff2f3343f2c3c4030f0c00f13337ff2
noncomputable def c5042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5042t⟩
theorem c5042t_closed : every (GhostNGram.checkLocal c5042M c5042S 1) c5042t.values = true := by
  decide +kernel
noncomputable def c5042 : VerifiedNonhalting4 := ⟨c5042M,
  GhostNGram.check_neverHalts c5042M c5042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5042t_closed)⟩
noncomputable def c5043M : Machine 4 := unpackMachine4 18635911217
noncomputable def c5043tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc80f2c3c83f2c3c4ccd00c3c3003c7ccd
noncomputable def c5043tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccff3c3bf0effc830ecc3bc33
noncomputable def c5043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c5043tl c5043tr
noncomputable def c5043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5043t⟩
theorem c5043tl_closed : every (GhostNGram.checkLocal c5043M c5043S 1) c5043tl.values = true := by
  decide +kernel
theorem c5043tr_closed : every (GhostNGram.checkLocal c5043M c5043S 1) c5043tr.values = true := by
  decide +kernel
theorem c5043t_closed : every (GhostNGram.checkLocal c5043M c5043S 1) c5043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c5043tl c5043tr (by decide +kernel) c5043tl_closed c5043tr_closed
noncomputable def c5043 : VerifiedNonhalting4 := ⟨c5043M,
  GhostNGram.check_neverHalts c5043M c5043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5043t_closed)⟩
noncomputable def c5044M : Machine 4 := unpackMachine4 18648711217
noncomputable def c5044tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x78f9fabf83b72fd79fc0078807abf801e377eafe0edcbf577e800000000601ab480001803b723d5dfa0edc8f5e7f0
noncomputable def c5044tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1dbabbf5940038f57d45000efd5f514ed58003d2500017d50a040007b942810000fd7a4740038f5ee35
noncomputable def c5044tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c5044tll c5044tlr
noncomputable def c5044trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3f9faf360001af72878076807af2e000f77ebcd80006bd238200000194e080006a853820001ca14e080006afaa1e
noncomputable def c5044trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1dbaf7334c003bf5e8cb01dbabeb34c003fb9469701da000163c0038003697000f7d51a5c0038f5e8cb
noncomputable def c5044tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019383645315) c5044trl c5044trr
noncomputable def c5044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31922650469) c5044tl c5044tr
noncomputable def c5044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0xfd787af6bdcd5f5e7eaefd007a7eae3d5fdca5f54d79fabbc0018000), (unpackWindows 4 3 5 0x1da76ac0038000), c5044t⟩
theorem c5044tll_closed : every (GhostNGram.checkLocal c5044M c5044S 2) c5044tll.values = true := by
  decide +kernel
theorem c5044tlr_closed : every (GhostNGram.checkLocal c5044M c5044S 2) c5044tlr.values = true := by
  decide +kernel
theorem c5044tl_closed : every (GhostNGram.checkLocal c5044M c5044S 2) c5044tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c5044tll c5044tlr (by decide +kernel) c5044tll_closed c5044tlr_closed
theorem c5044trl_closed : every (GhostNGram.checkLocal c5044M c5044S 2) c5044trl.values = true := by
  decide +kernel
theorem c5044trr_closed : every (GhostNGram.checkLocal c5044M c5044S 2) c5044trr.values = true := by
  decide +kernel
theorem c5044tr_closed : every (GhostNGram.checkLocal c5044M c5044S 2) c5044tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019383645315) c5044trl c5044trr (by decide +kernel) c5044trl_closed c5044trr_closed
theorem c5044t_closed : every (GhostNGram.checkLocal c5044M c5044S 2) c5044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31922650469) c5044tl c5044tr (by decide +kernel) c5044tl_closed c5044tr_closed
noncomputable def c5044 : VerifiedNonhalting4 := ⟨c5044M,
  GhostNGram.check_neverHalts c5044M c5044S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5044t_closed)⟩
noncomputable def c5045M : Machine 4 := unpackMachine4 18651911217
noncomputable def c5045tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3ed0382000f6c4ed540000065382000f37bed54ed58003b25000ef7bed54003e26fb5501ea3b6278007ae26f7d801eb6c4df6007abdef7d800000000601ab4800018001eb37bdf600000003281
noncomputable def c5045tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf89dab0c003db18ac3000ef7dab0c076800058f000e000da5c003cdf6ac3000e3b630d80005b1881e01da01db0b80004df681e00018c40e080003df681e000189da078ed58000483
noncomputable def c5045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82641794) c5045tl c5045tr
noncomputable def c5045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xb6303b6313b4df67bec01dad89e26f9bdef7bc0018000), (unpackWindows 4 3 5 0x1da76ac0038000), c5045t⟩
theorem c5045tl_closed : every (GhostNGram.checkLocal c5045M c5045S 2) c5045tl.values = true := by
  decide +kernel
theorem c5045tr_closed : every (GhostNGram.checkLocal c5045M c5045S 2) c5045tr.values = true := by
  decide +kernel
theorem c5045t_closed : every (GhostNGram.checkLocal c5045M c5045S 2) c5045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82641794) c5045tl c5045tr (by decide +kernel) c5045tl_closed c5045tr_closed
noncomputable def c5045 : VerifiedNonhalting4 := ⟨c5045M,
  GhostNGram.check_neverHalts c5045M c5045S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5045t_closed)⟩
noncomputable def c5046M : Machine 4 := unpackMachine4 18664711217
noncomputable def c5046tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8ccdf334cf100c3c3003c7cf1
noncomputable def c5046tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc33f0fcffe3cfbf3e0ffbffe
noncomputable def c5046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c5046tl c5046tr
noncomputable def c5046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5046t⟩
theorem c5046tl_closed : every (GhostNGram.checkLocal c5046M c5046S 1) c5046tl.values = true := by
  decide +kernel
theorem c5046tr_closed : every (GhostNGram.checkLocal c5046M c5046S 1) c5046tr.values = true := by
  decide +kernel
theorem c5046t_closed : every (GhostNGram.checkLocal c5046M c5046S 1) c5046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c5046tl c5046tr (by decide +kernel) c5046tl_closed c5046tr_closed
noncomputable def c5046 : VerifiedNonhalting4 := ⟨c5046M,
  GhostNGram.check_neverHalts c5046M c5046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5046t_closed)⟩
noncomputable def c5047M : Machine 4 := unpackMachine4 18667911217
noncomputable def c5047t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccfffcf833e3cfbc33f3cbccd33c80f100c3c3033343f2
noncomputable def c5047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5047t⟩
theorem c5047t_closed : every (GhostNGram.checkLocal c5047M c5047S 1) c5047t.values = true := by
  decide +kernel
noncomputable def c5047 : VerifiedNonhalting4 := ⟨c5047M,
  GhostNGram.check_neverHalts c5047M c5047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5047t_closed)⟩
noncomputable def c5048M : Machine 4 := unpackMachine4 18626319277
noncomputable def c5048tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fcbccdc0c83f203c70f100c3c30f030ccd
noncomputable def c5048tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff33f3cfff3ff3cfc3f30cfc3333cc33f
noncomputable def c5048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c5048tl c5048tr
noncomputable def c5048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5048t⟩
theorem c5048tl_closed : every (GhostNGram.checkLocal c5048M c5048S 1) c5048tl.values = true := by
  decide +kernel
theorem c5048tr_closed : every (GhostNGram.checkLocal c5048M c5048S 1) c5048tr.values = true := by
  decide +kernel
theorem c5048t_closed : every (GhostNGram.checkLocal c5048M c5048S 1) c5048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c5048tl c5048tr (by decide +kernel) c5048tl_closed c5048tr_closed
noncomputable def c5048 : VerifiedNonhalting4 := ⟨c5048M,
  GhostNGram.check_neverHalts c5048M c5048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5048t_closed)⟩
noncomputable def c5049M : Machine 4 := unpackMachine4 18626319337
noncomputable def c5049tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340f13334c0c00c3c300033c0c
noncomputable def c5049tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcf3ffcffc3ff0cccf3f3cc33f
noncomputable def c5049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5049tl c5049tr
noncomputable def c5049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5049t⟩
theorem c5049tl_closed : every (GhostNGram.checkLocal c5049M c5049S 1) c5049tl.values = true := by
  decide +kernel
theorem c5049tr_closed : every (GhostNGram.checkLocal c5049M c5049S 1) c5049tr.values = true := by
  decide +kernel
theorem c5049t_closed : every (GhostNGram.checkLocal c5049M c5049S 1) c5049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5049tl c5049tr (by decide +kernel) c5049tl_closed c5049tr_closed
noncomputable def c5049 : VerifiedNonhalting4 := ⟨c5049M,
  GhostNGram.check_neverHalts c5049M c5049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5049t_closed)⟩
noncomputable def c5050M : Machine 4 := unpackMachine4 18626319477
noncomputable def c5050t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fcf3ffcffc3f33cfcf30cfc3f2f337c3203c4030f0c3c3c3337c33
noncomputable def c5050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5050t⟩
theorem c5050t_closed : every (GhostNGram.checkLocal c5050M c5050S 1) c5050t.values = true := by
  decide +kernel
noncomputable def c5050 : VerifiedNonhalting4 := ⟨c5050M,
  GhostNGram.check_neverHalts c5050M c5050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5050t_closed)⟩
noncomputable def c5051M : Machine 4 := unpackMachine4 18626319537
noncomputable def c5051tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccdf3340f13ff3ffc0fc4cfcf3f03f000c3c30f0f03fc
noncomputable def c5051tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff3cfff3ff3ffff3f0ffcf3f0cccf33fcc33f
noncomputable def c5051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5051tl c5051tr
noncomputable def c5051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5051t⟩
theorem c5051tl_closed : every (GhostNGram.checkLocal c5051M c5051S 1) c5051tl.values = true := by
  decide +kernel
theorem c5051tr_closed : every (GhostNGram.checkLocal c5051M c5051S 1) c5051tr.values = true := by
  decide +kernel
theorem c5051t_closed : every (GhostNGram.checkLocal c5051M c5051S 1) c5051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5051tl c5051tr (by decide +kernel) c5051tl_closed c5051tr_closed
noncomputable def c5051 : VerifiedNonhalting4 := ⟨c5051M,
  GhostNGram.check_neverHalts c5051M c5051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5051t_closed)⟩
noncomputable def c5052M : Machine 4 := unpackMachine4 18626335277
noncomputable def c5052tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8cfdf3f40f100c3c30f0330f1
noncomputable def c5052tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fcc33cfc8ff2ffcbc33
noncomputable def c5052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5052tl c5052tr
noncomputable def c5052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5052t⟩
theorem c5052tl_closed : every (GhostNGram.checkLocal c5052M c5052S 1) c5052tl.values = true := by
  decide +kernel
theorem c5052tr_closed : every (GhostNGram.checkLocal c5052M c5052S 1) c5052tr.values = true := by
  decide +kernel
theorem c5052t_closed : every (GhostNGram.checkLocal c5052M c5052S 1) c5052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5052tl c5052tr (by decide +kernel) c5052tl_closed c5052tr_closed
noncomputable def c5052 : VerifiedNonhalting4 := ⟨c5052M,
  GhostNGram.check_neverHalts c5052M c5052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5052t_closed)⟩
noncomputable def c5053M : Machine 4 := unpackMachine4 18626335337
noncomputable def c5053t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fccfff3f43f2f0cfc0c03c400c00c3c303030cfd
noncomputable def c5053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5053t⟩
theorem c5053t_closed : every (GhostNGram.checkLocal c5053M c5053S 1) c5053t.values = true := by
  decide +kernel
noncomputable def c5053 : VerifiedNonhalting4 := ⟨c5053M,
  GhostNGram.check_neverHalts c5053M c5053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5053t_closed)⟩
noncomputable def c5054M : Machine 4 := unpackMachine4 18626335477
noncomputable def c5054t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f33ffc320fcbc3303c4cfd00c3c30f0f3cfd
noncomputable def c5054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5054t⟩
theorem c5054t_closed : every (GhostNGram.checkLocal c5054M c5054S 1) c5054t.values = true := by
  decide +kernel
noncomputable def c5054 : VerifiedNonhalting4 := ⟨c5054M,
  GhostNGram.check_neverHalts c5054M c5054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5054t_closed)⟩
noncomputable def c5055M : Machine 4 := unpackMachine4 18626335537
noncomputable def c5055tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c5055tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc3333f7cfd0fcbc3f
noncomputable def c5055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c5055tl c5055tr
noncomputable def c5055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5055t⟩
theorem c5055tl_closed : every (GhostNGram.checkLocal c5055M c5055S 1) c5055tl.values = true := by
  decide +kernel
theorem c5055tr_closed : every (GhostNGram.checkLocal c5055M c5055S 1) c5055tr.values = true := by
  decide +kernel
theorem c5055t_closed : every (GhostNGram.checkLocal c5055M c5055S 1) c5055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c5055tl c5055tr (by decide +kernel) c5055tl_closed c5055tr_closed
noncomputable def c5055 : VerifiedNonhalting4 := ⟨c5055M,
  GhostNGram.check_neverHalts c5055M c5055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5055t_closed)⟩
noncomputable def c5056M : Machine 4 := unpackMachine4 18632743217
noncomputable def c5056tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f403dc0f7c3df0c40f100c3c3030c70f1
noncomputable def c5056tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffccef0cfc3f033b0cecfc8ff2ffc8cce
noncomputable def c5056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5056tl c5056tr
noncomputable def c5056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5056t⟩
theorem c5056tl_closed : every (GhostNGram.checkLocal c5056M c5056S 1) c5056tl.values = true := by
  decide +kernel
theorem c5056tr_closed : every (GhostNGram.checkLocal c5056M c5056S 1) c5056tr.values = true := by
  decide +kernel
theorem c5056t_closed : every (GhostNGram.checkLocal c5056M c5056S 1) c5056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5056tl c5056tr (by decide +kernel) c5056tl_closed c5056tr_closed
noncomputable def c5056 : VerifiedNonhalting4 := ⟨c5056M,
  GhostNGram.check_neverHalts c5056M c5056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5056t_closed)⟩
noncomputable def c5057M : Machine 4 := unpackMachine4 18635943217
noncomputable def c5057tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8cfdf3f403203c70f100c3c30f0c7c3d
noncomputable def c5057tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc33f0fccff333bcce3fcbff2c038c33
noncomputable def c5057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5057tl c5057tr
noncomputable def c5057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5057t⟩
theorem c5057tl_closed : every (GhostNGram.checkLocal c5057M c5057S 1) c5057tl.values = true := by
  decide +kernel
theorem c5057tr_closed : every (GhostNGram.checkLocal c5057M c5057S 1) c5057tr.values = true := by
  decide +kernel
theorem c5057t_closed : every (GhostNGram.checkLocal c5057M c5057S 1) c5057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5057tl c5057tr (by decide +kernel) c5057tl_closed c5057tr_closed
noncomputable def c5057 : VerifiedNonhalting4 := ⟨c5057M,
  GhostNGram.check_neverHalts c5057M c5057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5057t_closed)⟩
noncomputable def c5058M : Machine 4 := unpackMachine4 18639143217
noncomputable def c5058tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8cfdf3f43f203c70f100c3c30f0c7c3d
noncomputable def c5058tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffc0ffc3f33fcc33ffc8ccef33bc33
noncomputable def c5058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c5058tl c5058tr
noncomputable def c5058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5058t⟩
theorem c5058tl_closed : every (GhostNGram.checkLocal c5058M c5058S 1) c5058tl.values = true := by
  decide +kernel
theorem c5058tr_closed : every (GhostNGram.checkLocal c5058M c5058S 1) c5058tr.values = true := by
  decide +kernel
theorem c5058t_closed : every (GhostNGram.checkLocal c5058M c5058S 1) c5058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c5058tl c5058tr (by decide +kernel) c5058tl_closed c5058tr_closed
noncomputable def c5058 : VerifiedNonhalting4 := ⟨c5058M,
  GhostNGram.check_neverHalts c5058M c5058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5058t_closed)⟩
noncomputable def c5059M : Machine 4 := unpackMachine4 18651943217
noncomputable def c5059tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3bda000f694fb58005bc16ed60000a0400000032817b76000163407cc2f0ac001f37bc2b0007c80b0ac000000000601ed4800018001f25bc2b0007cc21caf0
noncomputable def c5059tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf7857794003c395de501f77bc175407dc21c5d5000e585779407d80b05d501f65bc1754fb5c2f7bc13ed7085ef04fb596f7bc13ed77bdef0407dc2f05d5
noncomputable def c5059tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1079513938881) c5059tll c5059tlr
noncomputable def c5059trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1f70bde0b807ddef782e01f602de0b807dc21782e01f65bde0b80005e1091e00010e7247800042123823ed77842fc400000653820001ce48e09edd800582e
noncomputable def c5059trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3de10ccb000f0e7332c077800068f000e000de5c0039610ccb000f0bc21b8003def086e000f08738f8ef680b086e000e5bc21b8ef68000483
noncomputable def c5059tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32101174838) c5059trl c5059trr
noncomputable def c5059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1079536323569) c5059tl c5059tr
noncomputable def c5059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0x87390872f7bc2f72def085c05bdef085e05bc2f081610016000140018000), (unpackWindows 6 3 5 0x1edd80fb01de77b40038000), c5059t⟩
theorem c5059tll_closed : every (GhostNGram.checkLocal c5059M c5059S 2) c5059tll.values = true := by
  decide +kernel
theorem c5059tlr_closed : every (GhostNGram.checkLocal c5059M c5059S 2) c5059tlr.values = true := by
  decide +kernel
theorem c5059tl_closed : every (GhostNGram.checkLocal c5059M c5059S 2) c5059tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1079513938881) c5059tll c5059tlr (by decide +kernel) c5059tll_closed c5059tlr_closed
theorem c5059trl_closed : every (GhostNGram.checkLocal c5059M c5059S 2) c5059trl.values = true := by
  decide +kernel
theorem c5059trr_closed : every (GhostNGram.checkLocal c5059M c5059S 2) c5059trr.values = true := by
  decide +kernel
theorem c5059tr_closed : every (GhostNGram.checkLocal c5059M c5059S 2) c5059tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32101174838) c5059trl c5059trr (by decide +kernel) c5059trl_closed c5059trr_closed
theorem c5059t_closed : every (GhostNGram.checkLocal c5059M c5059S 2) c5059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1079536323569) c5059tl c5059tr (by decide +kernel) c5059tl_closed c5059tr_closed
noncomputable def c5059 : VerifiedNonhalting4 := ⟨c5059M,
  GhostNGram.check_neverHalts c5059M c5059S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5059t_closed)⟩
noncomputable def c5060M : Machine 4 := unpackMachine4 18664743217
noncomputable def c5060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33ffcfe0fc8cfef0cfc3d33f7c3100c3c3003c7cfd
noncomputable def c5060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5060t⟩
theorem c5060t_closed : every (GhostNGram.checkLocal c5060M c5060S 1) c5060t.values = true := by
  decide +kernel
noncomputable def c5060 : VerifiedNonhalting4 := ⟨c5060M,
  GhostNGram.check_neverHalts c5060M c5060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5060t_closed)⟩
noncomputable def c5061M : Machine 4 := unpackMachine4 18667943217
noncomputable def c5061t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfff0cfc3f33f83f2f0fbcfef3f7c3d33f7c3100c3c3003c7c32
noncomputable def c5061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5061t⟩
theorem c5061t_closed : every (GhostNGram.checkLocal c5061M c5061S 1) c5061t.values = true := by
  decide +kernel
noncomputable def c5061 : VerifiedNonhalting4 := ⟨c5061M,
  GhostNGram.check_neverHalts c5061M c5061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5061t_closed)⟩
noncomputable def c5062M : Machine 4 := unpackMachine4 18671143217
noncomputable def c5062t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33ffcfe0fc8cfef0cfc3d33f7c3100c3c3003c7cfd
noncomputable def c5062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5062t⟩
theorem c5062t_closed : every (GhostNGram.checkLocal c5062M c5062S 1) c5062t.values = true := by
  decide +kernel
noncomputable def c5062 : VerifiedNonhalting4 := ⟨c5062M,
  GhostNGram.check_neverHalts c5062M c5062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5062t_closed)⟩
noncomputable def c5063M : Machine 4 := unpackMachine4 18680743217
noncomputable def c5063t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ffc33f0fccfefff43f2f3f83fd33f7cfd03c4030f0c3c31f0f4ffd
noncomputable def c5063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5063t⟩
theorem c5063t_closed : every (GhostNGram.checkLocal c5063M c5063S 1) c5063t.values = true := by
  decide +kernel
noncomputable def c5063 : VerifiedNonhalting4 := ⟨c5063M,
  GhostNGram.check_neverHalts c5063M c5063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5063t_closed)⟩
noncomputable def c5064M : Machine 4 := unpackMachine4 18683943217
noncomputable def c5064tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe33f7cfd0fc80f100c3c30f0c7c3d
noncomputable def c5064tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc330ff8ffefffbc3f
noncomputable def c5064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c5064tl c5064tr
noncomputable def c5064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5064t⟩
theorem c5064tl_closed : every (GhostNGram.checkLocal c5064M c5064S 1) c5064tl.values = true := by
  decide +kernel
theorem c5064tr_closed : every (GhostNGram.checkLocal c5064M c5064S 1) c5064tr.values = true := by
  decide +kernel
theorem c5064t_closed : every (GhostNGram.checkLocal c5064M c5064S 1) c5064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c5064tl c5064tr (by decide +kernel) c5064tl_closed c5064tr_closed
noncomputable def c5064 : VerifiedNonhalting4 := ⟨c5064M,
  GhostNGram.check_neverHalts c5064M c5064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5064t_closed)⟩
noncomputable def c5065M : Machine 4 := unpackMachine4 18687143217
noncomputable def c5065tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8cfdf3f40f100c3c30f0c7c3d
noncomputable def c5065tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3fbc33f0ffcff
noncomputable def c5065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c5065tl c5065tr
noncomputable def c5065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5065t⟩
theorem c5065tl_closed : every (GhostNGram.checkLocal c5065M c5065S 1) c5065tl.values = true := by
  decide +kernel
theorem c5065tr_closed : every (GhostNGram.checkLocal c5065M c5065S 1) c5065tr.values = true := by
  decide +kernel
theorem c5065t_closed : every (GhostNGram.checkLocal c5065M c5065S 1) c5065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c5065tl c5065tr (by decide +kernel) c5065tl_closed c5065tr_closed
noncomputable def c5065 : VerifiedNonhalting4 := ⟨c5065M,
  GhostNGram.check_neverHalts c5065M c5065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5065t_closed)⟩
noncomputable def c5066M : Machine 4 := unpackMachine4 18632751217
noncomputable def c5066t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33ffc0ef3c83f2f0cccfdf3f703100c3c3003c4cf2
noncomputable def c5066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5066t⟩
theorem c5066t_closed : every (GhostNGram.checkLocal c5066M c5066S 1) c5066t.values = true := by
  decide +kernel
noncomputable def c5066 : VerifiedNonhalting4 := ⟨c5066M,
  GhostNGram.check_neverHalts c5066M c5066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5066t_closed)⟩
noncomputable def c5067M : Machine 4 := unpackMachine4 18635951217
noncomputable def c5067tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcbcfdc0cb0f100c3c3003c4cfd
noncomputable def c5067tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fcc333fcbff2f03bc33
noncomputable def c5067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5067tl c5067tr
noncomputable def c5067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5067t⟩
theorem c5067tl_closed : every (GhostNGram.checkLocal c5067M c5067S 1) c5067tl.values = true := by
  decide +kernel
theorem c5067tr_closed : every (GhostNGram.checkLocal c5067M c5067S 1) c5067tr.values = true := by
  decide +kernel
theorem c5067t_closed : every (GhostNGram.checkLocal c5067M c5067S 1) c5067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5067tl c5067tr (by decide +kernel) c5067tl_closed c5067tr_closed
noncomputable def c5067 : VerifiedNonhalting4 := ⟨c5067M,
  GhostNGram.check_neverHalts c5067M c5067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5067t_closed)⟩
noncomputable def c5068M : Machine 4 := unpackMachine4 18639151217
noncomputable def c5068tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0fd33f7cfd03c70f100c0c30f0c00fd
noncomputable def c5068tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cfc3f33ffc0e3fcbff2303b033
noncomputable def c5068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5068tl c5068tr
noncomputable def c5068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5068t⟩
theorem c5068tl_closed : every (GhostNGram.checkLocal c5068M c5068S 1) c5068tl.values = true := by
  decide +kernel
theorem c5068tr_closed : every (GhostNGram.checkLocal c5068M c5068S 1) c5068tr.values = true := by
  decide +kernel
theorem c5068t_closed : every (GhostNGram.checkLocal c5068M c5068S 1) c5068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5068tl c5068tr (by decide +kernel) c5068tl_closed c5068tr_closed
noncomputable def c5068 : VerifiedNonhalting4 := ⟨c5068M,
  GhostNGram.check_neverHalts c5068M c5068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5068t_closed)⟩
noncomputable def c5069M : Machine 4 := unpackMachine4 18648751217
noncomputable def c5069t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33ffc0ef0c83f2f0cfc3d33f40f100c3c3030f7cfd
noncomputable def c5069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5069t⟩
theorem c5069t_closed : every (GhostNGram.checkLocal c5069M c5069S 1) c5069t.values = true := by
  decide +kernel
noncomputable def c5069 : VerifiedNonhalting4 := ⟨c5069M,
  GhostNGram.check_neverHalts c5069M c5069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5069t_closed)⟩
noncomputable def c5070M : Machine 4 := unpackMachine4 18651951217
noncomputable def c5070t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccff30ccc0ef03bc330fcbcfd00c80f100c3c3033f400e
noncomputable def c5070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5070t⟩
theorem c5070t_closed : every (GhostNGram.checkLocal c5070M c5070S 1) c5070t.values = true := by
  decide +kernel
noncomputable def c5070 : VerifiedNonhalting4 := ⟨c5070M,
  GhostNGram.check_neverHalts c5070M c5070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5070t_closed)⟩
noncomputable def c5071M : Machine 4 := unpackMachine4 18655151217
noncomputable def c5071t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f33ffc0ef0ccc3f33f7cfd00c3c3003c43f2
noncomputable def c5071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5071t⟩
theorem c5071t_closed : every (GhostNGram.checkLocal c5071M c5071S 1) c5071t.values = true := by
  decide +kernel
noncomputable def c5071 : VerifiedNonhalting4 := ⟨c5071M,
  GhostNGram.check_neverHalts c5071M c5071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5071t_closed)⟩
noncomputable def c5072M : Machine 4 := unpackMachine4 18661551217
noncomputable def c5072t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffc3ef0cfc3f33f7cfd00c3c3003c43f2
noncomputable def c5072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5072t⟩
theorem c5072t_closed : every (GhostNGram.checkLocal c5072M c5072S 1) c5072t.values = true := by
  decide +kernel
noncomputable def c5072 : VerifiedNonhalting4 := ⟨c5072M,
  GhostNGram.check_neverHalts c5072M c5072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5072t_closed)⟩
noncomputable def c5073M : Machine 4 := unpackMachine4 18664751217
noncomputable def c5073t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfff0cfc3f33f83f2f0fbcfef3f7c3d33f7c3100c3c3003c7c32
noncomputable def c5073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5073t⟩
theorem c5073t_closed : every (GhostNGram.checkLocal c5073M c5073S 1) c5073t.values = true := by
  decide +kernel
noncomputable def c5073 : VerifiedNonhalting4 := ⟨c5073M,
  GhostNGram.check_neverHalts c5073M c5073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5073t_closed)⟩
noncomputable def c5074M : Machine 4 := unpackMachine4 18667951217
noncomputable def c5074t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f33fc3f2f0fbc3333f7cfd00c3c3003c7c32
noncomputable def c5074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5074t⟩
theorem c5074t_closed : every (GhostNGram.checkLocal c5074M c5074S 1) c5074t.values = true := by
  decide +kernel
noncomputable def c5074 : VerifiedNonhalting4 := ⟨c5074M,
  GhostNGram.check_neverHalts c5074M c5074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5074t_closed)⟩
noncomputable def c5075M : Machine 4 := unpackMachine4 18671151217
noncomputable def c5075t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffc3ef0cfc3f33f7cfd00c3c3003c43f2
noncomputable def c5075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5075t⟩
theorem c5075t_closed : every (GhostNGram.checkLocal c5075M c5075S 1) c5075t.values = true := by
  decide +kernel
noncomputable def c5075 : VerifiedNonhalting4 := ⟨c5075M,
  GhostNGram.check_neverHalts c5075M c5075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5075t_closed)⟩
noncomputable def c5076M : Machine 4 := unpackMachine4 18680751217
noncomputable def c5076t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffc3ef0cfc3f33f7cfd00c3c3003c43f2
noncomputable def c5076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5076t⟩
theorem c5076t_closed : every (GhostNGram.checkLocal c5076M c5076S 1) c5076t.values = true := by
  decide +kernel
noncomputable def c5076 : VerifiedNonhalting4 := ⟨c5076M,
  GhostNGram.check_neverHalts c5076M c5076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5076t_closed)⟩
noncomputable def c5077M : Machine 4 := unpackMachine4 18683951217
noncomputable def c5077tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfe0fcbc3e33f8cfd00c3c3003c7cfd
noncomputable def c5077tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f3ffbffef0cccff
noncomputable def c5077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c5077tl c5077tr
noncomputable def c5077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5077t⟩
theorem c5077tl_closed : every (GhostNGram.checkLocal c5077M c5077S 1) c5077tl.values = true := by
  decide +kernel
theorem c5077tr_closed : every (GhostNGram.checkLocal c5077M c5077S 1) c5077tr.values = true := by
  decide +kernel
theorem c5077t_closed : every (GhostNGram.checkLocal c5077M c5077S 1) c5077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c5077tl c5077tr (by decide +kernel) c5077tl_closed c5077tr_closed
noncomputable def c5077 : VerifiedNonhalting4 := ⟨c5077M,
  GhostNGram.check_neverHalts c5077M c5077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5077t_closed)⟩
noncomputable def c5078M : Machine 4 := unpackMachine4 18687151217
noncomputable def c5078t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc3ef0cfc3f33f7cfd00c3c3003c43f2
noncomputable def c5078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5078t⟩
theorem c5078t_closed : every (GhostNGram.checkLocal c5078M c5078S 1) c5078t.values = true := by
  decide +kernel
noncomputable def c5078 : VerifiedNonhalting4 := ⟨c5078M,
  GhostNGram.check_neverHalts c5078M c5078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5078t_closed)⟩
noncomputable def c5079M : Machine 4 := unpackMachine4 18626359217
noncomputable def c5079t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fcbc33f0fccfd00c3c3003c7cfd
noncomputable def c5079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5079t⟩
theorem c5079t_closed : every (GhostNGram.checkLocal c5079M c5079S 1) c5079t.values = true := by
  decide +kernel
noncomputable def c5079 : VerifiedNonhalting4 := ⟨c5079M,
  GhostNGram.check_neverHalts c5079M c5079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5079t_closed)⟩
noncomputable def c5080M : Machine 4 := unpackMachine4 18626375237
noncomputable def c5080tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c73cc3f33fcc03330cc00c3c3000303cc
noncomputable def c5080tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc33f0fccffcfc8ff233f7cfd0fcbff2
noncomputable def c5080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c5080tl c5080tr
noncomputable def c5080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5080t⟩
theorem c5080tl_closed : every (GhostNGram.checkLocal c5080M c5080S 1) c5080tl.values = true := by
  decide +kernel
theorem c5080tr_closed : every (GhostNGram.checkLocal c5080M c5080S 1) c5080tr.values = true := by
  decide +kernel
theorem c5080t_closed : every (GhostNGram.checkLocal c5080M c5080S 1) c5080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c5080tl c5080tr (by decide +kernel) c5080tl_closed c5080tr_closed
noncomputable def c5080 : VerifiedNonhalting4 := ⟨c5080M,
  GhostNGram.check_neverHalts c5080M c5080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5080t_closed)⟩
noncomputable def c5081M : Machine 4 := unpackMachine4 18626375257
noncomputable def c5081tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdff300f10fc7ff00f303f000c3c303fc0fcc
noncomputable def c5081tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3ffffd0fcb3fdf3f43fd3ff7c33
noncomputable def c5081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c5081tl c5081tr
noncomputable def c5081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5081t⟩
theorem c5081tl_closed : every (GhostNGram.checkLocal c5081M c5081S 1) c5081tl.values = true := by
  decide +kernel
theorem c5081tr_closed : every (GhostNGram.checkLocal c5081M c5081S 1) c5081tr.values = true := by
  decide +kernel
theorem c5081t_closed : every (GhostNGram.checkLocal c5081M c5081S 1) c5081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c5081tl c5081tr (by decide +kernel) c5081tl_closed c5081tr_closed
noncomputable def c5081 : VerifiedNonhalting4 := ⟨c5081M,
  GhostNGram.check_neverHalts c5081M c5081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5081t_closed)⟩
noncomputable def c5082M : Machine 4 := unpackMachine4 18626375297
noncomputable def c5082tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40f1c3c4cfdcf30fcc00c3c300f33fcc
noncomputable def c5082tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0ffc3fccfff0ccc3fcfc8ff2ffcbc3f
noncomputable def c5082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5082tl c5082tr
noncomputable def c5082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5082t⟩
theorem c5082tl_closed : every (GhostNGram.checkLocal c5082M c5082S 1) c5082tl.values = true := by
  decide +kernel
theorem c5082tr_closed : every (GhostNGram.checkLocal c5082M c5082S 1) c5082tr.values = true := by
  decide +kernel
theorem c5082t_closed : every (GhostNGram.checkLocal c5082M c5082S 1) c5082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5082tl c5082tr (by decide +kernel) c5082tl_closed c5082tr_closed
noncomputable def c5082 : VerifiedNonhalting4 := ⟨c5082M,
  GhostNGram.check_neverHalts c5082M c5082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5082t_closed)⟩
noncomputable def c5083M : Machine 4 := unpackMachine4 18626375337
noncomputable def c5083tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff303cc3f33f0c0c30f0cf330c0cffc000cfcc0030f0c0330f3c3c0c
noncomputable def c5083tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcffff3f0fccfffccc3f2f0ccffd33f7cfdfff7cf3
noncomputable def c5083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c5083tl c5083tr
noncomputable def c5083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5083t⟩
theorem c5083tl_closed : every (GhostNGram.checkLocal c5083M c5083S 1) c5083tl.values = true := by
  decide +kernel
theorem c5083tr_closed : every (GhostNGram.checkLocal c5083M c5083S 1) c5083tr.values = true := by
  decide +kernel
theorem c5083t_closed : every (GhostNGram.checkLocal c5083M c5083S 1) c5083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c5083tl c5083tr (by decide +kernel) c5083tl_closed c5083tr_closed
noncomputable def c5083 : VerifiedNonhalting4 := ⟨c5083M,
  GhostNGram.check_neverHalts c5083M c5083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5083t_closed)⟩
noncomputable def c5084M : Machine 4 := unpackMachine4 18626375357
noncomputable def c5084tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333c0cfc300cc03c3cf000c3c30fcc3ff0
noncomputable def c5084tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d0fc4c3df0f43310f30fccff300f1
noncomputable def c5084tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c5084tll c5084tlr
noncomputable def c5084trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3303c83f2f0ccffdfcf4cfdf3f7ffd
noncomputable def c5084trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3fffccc3ff0fff3f
noncomputable def c5084tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c5084trl c5084trr
noncomputable def c5084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c5084tl c5084tr
noncomputable def c5084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5084t⟩
theorem c5084tll_closed : every (GhostNGram.checkLocal c5084M c5084S 1) c5084tll.values = true := by
  decide +kernel
theorem c5084tlr_closed : every (GhostNGram.checkLocal c5084M c5084S 1) c5084tlr.values = true := by
  decide +kernel
theorem c5084tl_closed : every (GhostNGram.checkLocal c5084M c5084S 1) c5084tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c5084tll c5084tlr (by decide +kernel) c5084tll_closed c5084tlr_closed
theorem c5084trl_closed : every (GhostNGram.checkLocal c5084M c5084S 1) c5084trl.values = true := by
  decide +kernel
theorem c5084trr_closed : every (GhostNGram.checkLocal c5084M c5084S 1) c5084trr.values = true := by
  decide +kernel
theorem c5084tr_closed : every (GhostNGram.checkLocal c5084M c5084S 1) c5084tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c5084trl c5084trr (by decide +kernel) c5084trl_closed c5084trr_closed
theorem c5084t_closed : every (GhostNGram.checkLocal c5084M c5084S 1) c5084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c5084tl c5084tr (by decide +kernel) c5084tl_closed c5084tr_closed
noncomputable def c5084 : VerifiedNonhalting4 := ⟨c5084M,
  GhostNGram.check_neverHalts c5084M c5084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5084t_closed)⟩
noncomputable def c5085M : Machine 4 := unpackMachine4 18626375397
noncomputable def c5085tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fd33f7cfd03c4fccff303f1f330ff0f030cf000c3c300fc03cc
noncomputable def c5085tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcfc33f3cfccff30fcff3ffcccf3f0cc333f3cfc3f
noncomputable def c5085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5085tl c5085tr
noncomputable def c5085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5085t⟩
theorem c5085tl_closed : every (GhostNGram.checkLocal c5085M c5085S 1) c5085tl.values = true := by
  decide +kernel
theorem c5085tr_closed : every (GhostNGram.checkLocal c5085M c5085S 1) c5085tr.values = true := by
  decide +kernel
theorem c5085t_closed : every (GhostNGram.checkLocal c5085M c5085S 1) c5085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5085tl c5085tr (by decide +kernel) c5085tl_closed c5085tr_closed
noncomputable def c5085 : VerifiedNonhalting4 := ⟨c5085M,
  GhostNGram.check_neverHalts c5085M c5085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5085t_closed)⟩
noncomputable def c5086M : Machine 4 := unpackMachine4 18626375437
noncomputable def c5086t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfff0cfc3ff3f40f133f43f23ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c5086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5086t⟩
theorem c5086t_closed : every (GhostNGram.checkLocal c5086M c5086S 1) c5086t.values = true := by
  decide +kernel
noncomputable def c5086 : VerifiedNonhalting4 := ⟨c5086M,
  GhostNGram.check_neverHalts c5086M c5086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5086t_closed)⟩
noncomputable def c5087M : Machine 4 := unpackMachine4 18626375457
noncomputable def c5087t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fccfff3f43f2f0cfffc03c43fc00c3c303ff0cfd
noncomputable def c5087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5087t⟩
theorem c5087t_closed : every (GhostNGram.checkLocal c5087M c5087S 1) c5087t.values = true := by
  decide +kernel
noncomputable def c5087 : VerifiedNonhalting4 := ⟨c5087M,
  GhostNGram.check_neverHalts c5087M c5087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5087t_closed)⟩
noncomputable def c5088M : Machine 4 := unpackMachine4 18626375497
noncomputable def c5088t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc33f3f43f2f0ffffc03c43fc00c3c303ff0cfd
noncomputable def c5088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5088t⟩
theorem c5088t_closed : every (GhostNGram.checkLocal c5088M c5088S 1) c5088t.values = true := by
  decide +kernel
noncomputable def c5088 : VerifiedNonhalting4 := ⟨c5088M,
  GhostNGram.check_neverHalts c5088M c5088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5088t_closed)⟩
noncomputable def c5089M : Machine 4 := unpackMachine4 18626375537
noncomputable def c5089tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc7ffc03c43fc00c3c300fc0ffc
noncomputable def c5089tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3ff3f43f2f0cccff
noncomputable def c5089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c5089tl c5089tr
noncomputable def c5089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5089t⟩
theorem c5089tl_closed : every (GhostNGram.checkLocal c5089M c5089S 1) c5089tl.values = true := by
  decide +kernel
theorem c5089tr_closed : every (GhostNGram.checkLocal c5089M c5089S 1) c5089tr.values = true := by
  decide +kernel
theorem c5089t_closed : every (GhostNGram.checkLocal c5089M c5089S 1) c5089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c5089tl c5089tr (by decide +kernel) c5089tl_closed c5089tr_closed
noncomputable def c5089 : VerifiedNonhalting4 := ⟨c5089M,
  GhostNGram.check_neverHalts c5089M c5089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5089t_closed)⟩
noncomputable def c5090M : Machine 4 := unpackMachine4 18626375557
noncomputable def c5090tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40f10fc4cfd0ff0ffc00c3c300fc3ffc
noncomputable def c5090tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc333ff7ffd0fcbc3f
noncomputable def c5090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c5090tl c5090tr
noncomputable def c5090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5090t⟩
theorem c5090tl_closed : every (GhostNGram.checkLocal c5090M c5090S 1) c5090tl.values = true := by
  decide +kernel
theorem c5090tr_closed : every (GhostNGram.checkLocal c5090M c5090S 1) c5090tr.values = true := by
  decide +kernel
theorem c5090t_closed : every (GhostNGram.checkLocal c5090M c5090S 1) c5090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c5090tl c5090tr (by decide +kernel) c5090tl_closed c5090tr_closed
noncomputable def c5090 : VerifiedNonhalting4 := ⟨c5090M,
  GhostNGram.check_neverHalts c5090M c5090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5090t_closed)⟩
noncomputable def c5091M : Machine 4 := unpackMachine4 18626375597
noncomputable def c5091tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdfff00f133f43fc00c3c3033f0ffc
noncomputable def c5091tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c5091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5091tl c5091tr
noncomputable def c5091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5091t⟩
theorem c5091tl_closed : every (GhostNGram.checkLocal c5091M c5091S 1) c5091tl.values = true := by
  decide +kernel
theorem c5091tr_closed : every (GhostNGram.checkLocal c5091M c5091S 1) c5091tr.values = true := by
  decide +kernel
theorem c5091t_closed : every (GhostNGram.checkLocal c5091M c5091S 1) c5091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5091tl c5091tr (by decide +kernel) c5091tl_closed c5091tr_closed
noncomputable def c5091 : VerifiedNonhalting4 := ⟨c5091M,
  GhostNGram.check_neverHalts c5091M c5091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5091t_closed)⟩
noncomputable def c5092M : Machine 4 := unpackMachine4 18626383217
noncomputable def c5092t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffc3f0fcbc3333fcffdf3f43fd0fc4030f0c00f133f7ffd
noncomputable def c5092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5092t⟩
theorem c5092t_closed : every (GhostNGram.checkLocal c5092M c5092S 1) c5092t.values = true := by
  decide +kernel
noncomputable def c5092 : VerifiedNonhalting4 := ⟨c5092M,
  GhostNGram.check_neverHalts c5092M c5092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5092t_closed)⟩
noncomputable def c5093M : Machine 4 := unpackMachine4 18632791217
noncomputable def c5093tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8cfdf3f40fd00c3c3003c70fd
noncomputable def c5093tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fffceffc83ce3f3bc33
noncomputable def c5093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c5093tl c5093tr
noncomputable def c5093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5093t⟩
theorem c5093tl_closed : every (GhostNGram.checkLocal c5093M c5093S 1) c5093tl.values = true := by
  decide +kernel
theorem c5093tr_closed : every (GhostNGram.checkLocal c5093M c5093S 1) c5093tr.values = true := by
  decide +kernel
theorem c5093t_closed : every (GhostNGram.checkLocal c5093M c5093S 1) c5093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c5093tl c5093tr (by decide +kernel) c5093tl_closed c5093tr_closed
noncomputable def c5093 : VerifiedNonhalting4 := ⟨c5093M,
  GhostNGram.check_neverHalts c5093M c5093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5093t_closed)⟩
noncomputable def c5094M : Machine 4 := unpackMachine4 18635991217
noncomputable def c5094tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2ffc80320fcb3f2c3c4cfd00c3c3003c7cfd
noncomputable def c5094tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcc33f0cfc3fcf38fce033b0ce0f3bfce
noncomputable def c5094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c5094tl c5094tr
noncomputable def c5094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5094t⟩
theorem c5094tl_closed : every (GhostNGram.checkLocal c5094M c5094S 1) c5094tl.values = true := by
  decide +kernel
theorem c5094tr_closed : every (GhostNGram.checkLocal c5094M c5094S 1) c5094tr.values = true := by
  decide +kernel
theorem c5094t_closed : every (GhostNGram.checkLocal c5094M c5094S 1) c5094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c5094tl c5094tr (by decide +kernel) c5094tl_closed c5094tr_closed
noncomputable def c5094 : VerifiedNonhalting4 := ⟨c5094M,
  GhostNGram.check_neverHalts c5094M c5094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5094t_closed)⟩
noncomputable def c5095M : Machine 4 := unpackMachine4 18639191217
noncomputable def c5095tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff2c3c4cfd00c3c3003c7cfd
noncomputable def c5095tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0ffc3fccfff0ccc3fcf38fceff3bc3f
noncomputable def c5095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c5095tl c5095tr
noncomputable def c5095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5095t⟩
theorem c5095tl_closed : every (GhostNGram.checkLocal c5095M c5095S 1) c5095tl.values = true := by
  decide +kernel
theorem c5095tr_closed : every (GhostNGram.checkLocal c5095M c5095S 1) c5095tr.values = true := by
  decide +kernel
theorem c5095t_closed : every (GhostNGram.checkLocal c5095M c5095S 1) c5095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c5095tl c5095tr (by decide +kernel) c5095tl_closed c5095tr_closed
noncomputable def c5095 : VerifiedNonhalting4 := ⟨c5095M,
  GhostNGram.check_neverHalts c5095M c5095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5095t_closed)⟩
noncomputable def c5096M : Machine 4 := unpackMachine4 18664791217
noncomputable def c5096t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fccff3ffbffef0cfcfd0fc80f100c3c3033f43fe
noncomputable def c5096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5096t⟩
theorem c5096t_closed : every (GhostNGram.checkLocal c5096M c5096S 1) c5096t.values = true := by
  decide +kernel
noncomputable def c5096 : VerifiedNonhalting4 := ⟨c5096M,
  GhostNGram.check_neverHalts c5096M c5096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5096t_closed)⟩
noncomputable def c5097M : Machine 4 := unpackMachine4 18667991217
noncomputable def c5097t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ffc33f0fcffef3f83fefffbc3ef0c83f233f4030f0c00f1f3f4cfe
noncomputable def c5097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5097t⟩
theorem c5097t_closed : every (GhostNGram.checkLocal c5097M c5097S 1) c5097t.values = true := by
  decide +kernel
noncomputable def c5097 : VerifiedNonhalting4 := ⟨c5097M,
  GhostNGram.check_neverHalts c5097M c5097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5097t_closed)⟩
noncomputable def c5098M : Machine 4 := unpackMachine4 18671191217
noncomputable def c5098t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc333ffbffef0ffcfd0fc80f100c3c3033f43fe
noncomputable def c5098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5098t⟩
theorem c5098t_closed : every (GhostNGram.checkLocal c5098M c5098S 1) c5098t.values = true := by
  decide +kernel
noncomputable def c5098 : VerifiedNonhalting4 := ⟨c5098M,
  GhostNGram.check_neverHalts c5098M c5098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5098t_closed)⟩
noncomputable def c5099M : Machine 4 := unpackMachine4 18680791217
noncomputable def c5099tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffdf3f43fd3ff43f100c3c3003c4cfd
noncomputable def c5099tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc330ff8ffefffbc3f
noncomputable def c5099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5099tl c5099tr
noncomputable def c5099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5099t⟩
theorem c5099tl_closed : every (GhostNGram.checkLocal c5099M c5099S 1) c5099tl.values = true := by
  decide +kernel
theorem c5099tr_closed : every (GhostNGram.checkLocal c5099M c5099S 1) c5099tr.values = true := by
  decide +kernel
theorem c5099t_closed : every (GhostNGram.checkLocal c5099M c5099S 1) c5099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5099tl c5099tr (by decide +kernel) c5099tl_closed c5099tr_closed
noncomputable def c5099 : VerifiedNonhalting4 := ⟨c5099M,
  GhostNGram.check_neverHalts c5099M c5099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5099t_closed)⟩
noncomputable def c5100M : Machine 4 := unpackMachine4 18683991217
noncomputable def c5100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffff0ffffef0cccff0ffbcfd0fc80f100c3c3033f4ffe
noncomputable def c5100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5100t⟩
theorem c5100t_closed : every (GhostNGram.checkLocal c5100M c5100S 1) c5100t.values = true := by
  decide +kernel
noncomputable def c5100 : VerifiedNonhalting4 := ⟨c5100M,
  GhostNGram.check_neverHalts c5100M c5100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5100t_closed)⟩
noncomputable def c5101M : Machine 4 := unpackMachine4 18687191217
noncomputable def c5101tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0333c0fc33fe3cffbf3fe3c3f7f0fd000c3f030003c403f2
noncomputable def c5101tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc0fff0fffcffff0cffcf3ff0c3fcf0fffc3fff3ff
noncomputable def c5101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c5101tl c5101tr
noncomputable def c5101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c5101t⟩
theorem c5101tl_closed : every (GhostNGram.checkLocal c5101M c5101S 2) c5101tl.values = true := by
  decide +kernel
theorem c5101tr_closed : every (GhostNGram.checkLocal c5101M c5101S 2) c5101tr.values = true := by
  decide +kernel
theorem c5101t_closed : every (GhostNGram.checkLocal c5101M c5101S 2) c5101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c5101tl c5101tr (by decide +kernel) c5101tl_closed c5101tr_closed
noncomputable def c5101 : VerifiedNonhalting4 := ⟨c5101M,
  GhostNGram.check_neverHalts c5101M c5101S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5101t_closed)⟩
noncomputable def c5102M : Machine 4 := unpackMachine4 18626399217
noncomputable def c5102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0fffcfd0fc80f100c3c3033f7c33
noncomputable def c5102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5102t⟩
theorem c5102t_closed : every (GhostNGram.checkLocal c5102M c5102S 1) c5102t.values = true := by
  decide +kernel
noncomputable def c5102 : VerifiedNonhalting4 := ⟨c5102M,
  GhostNGram.check_neverHalts c5102M c5102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5102t_closed)⟩
noncomputable def c5103M : Machine 4 := unpackMachine4 18693447237
noncomputable def c5103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccfff33bff2333bc33cfcb0f10fcbc3100c300c03c4ff2
noncomputable def c5103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5103t⟩
theorem c5103t_closed : every (GhostNGram.checkLocal c5103M c5103S 1) c5103t.values = true := by
  decide +kernel
noncomputable def c5103 : VerifiedNonhalting4 := ⟨c5103M,
  GhostNGram.check_neverHalts c5103M c5103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5103t_closed)⟩
noncomputable def c5104M : Machine 4 := unpackMachine4 18693447257
noncomputable def c5104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3c40f2c3cbc3100c300c00c40f1
noncomputable def c5104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ffcce3fcbff2333bc33
noncomputable def c5104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5104tl c5104tr
noncomputable def c5104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5104t⟩
theorem c5104tl_closed : every (GhostNGram.checkLocal c5104M c5104S 1) c5104tl.values = true := by
  decide +kernel
theorem c5104tr_closed : every (GhostNGram.checkLocal c5104M c5104S 1) c5104tr.values = true := by
  decide +kernel
theorem c5104t_closed : every (GhostNGram.checkLocal c5104M c5104S 1) c5104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5104tl c5104tr (by decide +kernel) c5104tl_closed c5104tr_closed
noncomputable def c5104 : VerifiedNonhalting4 := ⟨c5104M,
  GhostNGram.check_neverHalts c5104M c5104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5104t_closed)⟩
noncomputable def c5105M : Machine 4 := unpackMachine4 18693447277
noncomputable def c5105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc80320fc80f100c300cf0c70f1
noncomputable def c5105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fcc33ffc8ccef33bc33
noncomputable def c5105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c5105tl c5105tr
noncomputable def c5105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5105t⟩
theorem c5105tl_closed : every (GhostNGram.checkLocal c5105M c5105S 1) c5105tl.values = true := by
  decide +kernel
theorem c5105tr_closed : every (GhostNGram.checkLocal c5105M c5105S 1) c5105tr.values = true := by
  decide +kernel
theorem c5105t_closed : every (GhostNGram.checkLocal c5105M c5105S 1) c5105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c5105tl c5105tr (by decide +kernel) c5105tl_closed c5105tr_closed
noncomputable def c5105 : VerifiedNonhalting4 := ⟨c5105M,
  GhostNGram.check_neverHalts c5105M c5105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5105t_closed)⟩
noncomputable def c5106M : Machine 4 := unpackMachine4 18693447297
noncomputable def c5106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcb0f10fcb3f230c7c3100c000cc0300f1
noncomputable def c5106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cfc3f33ffcce033b0ce3338033
noncomputable def c5106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c5106tl c5106tr
noncomputable def c5106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5106t⟩
theorem c5106tl_closed : every (GhostNGram.checkLocal c5106M c5106S 1) c5106tl.values = true := by
  decide +kernel
theorem c5106tr_closed : every (GhostNGram.checkLocal c5106M c5106S 1) c5106tr.values = true := by
  decide +kernel
theorem c5106t_closed : every (GhostNGram.checkLocal c5106M c5106S 1) c5106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c5106tl c5106tr (by decide +kernel) c5106tl_closed c5106tr_closed
noncomputable def c5106 : VerifiedNonhalting4 := ⟨c5106M,
  GhostNGram.check_neverHalts c5106M c5106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5106t_closed)⟩
noncomputable def c5107M : Machine 4 := unpackMachine4 18693447357
noncomputable def c5107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fcc3ff0ffcce0338ccef0cc0f2f0c40f100c4030003300c30c43f2
noncomputable def c5107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5107t⟩
theorem c5107t_closed : every (GhostNGram.checkLocal c5107M c5107S 1) c5107t.values = true := by
  decide +kernel
noncomputable def c5107 : VerifiedNonhalting4 := ⟨c5107M,
  GhostNGram.check_neverHalts c5107M c5107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5107t_closed)⟩
noncomputable def c5108M : Machine 4 := unpackMachine4 18693447377
noncomputable def c5108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fccff333bccef0ccc32f0cbc3100c300c03c43f2
noncomputable def c5108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5108t⟩
theorem c5108t_closed : every (GhostNGram.checkLocal c5108M c5108S 1) c5108t.values = true := by
  decide +kernel
noncomputable def c5108 : VerifiedNonhalting4 := ⟨c5108M,
  GhostNGram.check_neverHalts c5108M c5108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5108t_closed)⟩
noncomputable def c5109M : Machine 4 := unpackMachine4 18693447397
noncomputable def c5109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f33ffcce30cfc3303c43f200c300cf0c4cce
noncomputable def c5109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5109t⟩
theorem c5109t_closed : every (GhostNGram.checkLocal c5109M c5109S 1) c5109t.values = true := by
  decide +kernel
noncomputable def c5109 : VerifiedNonhalting4 := ⟨c5109M,
  GhostNGram.check_neverHalts c5109M c5109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5109t_closed)⟩
noncomputable def c5110M : Machine 4 := unpackMachine4 18693447457
noncomputable def c5110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f203c70f10fc8c3100c003cc0f3c31
noncomputable def c5110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cfc3f33fccceffc80cec33bcce
noncomputable def c5110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c5110tl c5110tr
noncomputable def c5110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5110t⟩
theorem c5110tl_closed : every (GhostNGram.checkLocal c5110M c5110S 1) c5110tl.values = true := by
  decide +kernel
theorem c5110tr_closed : every (GhostNGram.checkLocal c5110M c5110S 1) c5110tr.values = true := by
  decide +kernel
theorem c5110t_closed : every (GhostNGram.checkLocal c5110M c5110S 1) c5110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c5110tl c5110tr (by decide +kernel) c5110tl_closed c5110tr_closed
noncomputable def c5110 : VerifiedNonhalting4 := ⟨c5110M,
  GhostNGram.check_neverHalts c5110M c5110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5110t_closed)⟩
noncomputable def c5111M : Machine 4 := unpackMachine4 18693447477
noncomputable def c5111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffcceffc8ccef0cf3f230c83f203c4030c0f3c31c3c4ff2
noncomputable def c5111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5111t⟩
theorem c5111t_closed : every (GhostNGram.checkLocal c5111M c5111S 1) c5111t.values = true := by
  decide +kernel
noncomputable def c5111 : VerifiedNonhalting4 := ⟨c5111M,
  GhostNGram.check_neverHalts c5111M c5111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5111t_closed)⟩
noncomputable def c5112M : Machine 4 := unpackMachine4 18693447497
noncomputable def c5112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33fcc33333bccef0ccff20fcb3f203c4030c0f3c31c3c7ff2
noncomputable def c5112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5112t⟩
theorem c5112t_closed : every (GhostNGram.checkLocal c5112M c5112S 1) c5112t.values = true := by
  decide +kernel
noncomputable def c5112 : VerifiedNonhalting4 := ⟨c5112M,
  GhostNGram.check_neverHalts c5112M c5112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5112t_closed)⟩
noncomputable def c5113M : Machine 4 := unpackMachine4 18693447557
noncomputable def c5113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4ff103c4cf1f3c43fccff00fc00c303cc3f3c31
noncomputable def c5113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fcfceff3bcce0fc8cce0f3bc33
noncomputable def c5113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c5113tl c5113tr
noncomputable def c5113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5113t⟩
theorem c5113tl_closed : every (GhostNGram.checkLocal c5113M c5113S 1) c5113tl.values = true := by
  decide +kernel
theorem c5113tr_closed : every (GhostNGram.checkLocal c5113M c5113S 1) c5113tr.values = true := by
  decide +kernel
theorem c5113t_closed : every (GhostNGram.checkLocal c5113M c5113S 1) c5113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c5113tl c5113tr (by decide +kernel) c5113tl_closed c5113tr_closed
noncomputable def c5113 : VerifiedNonhalting4 := ⟨c5113M,
  GhostNGram.check_neverHalts c5113M c5113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5113t_closed)⟩
noncomputable def c5114M : Machine 4 := unpackMachine4 18693447577
noncomputable def c5114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fccff333bccef0cccf2f3cbc3100c303c03c43f2
noncomputable def c5114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5114t⟩
theorem c5114t_closed : every (GhostNGram.checkLocal c5114M c5114S 1) c5114t.values = true := by
  decide +kernel
noncomputable def c5114 : VerifiedNonhalting4 := ⟨c5114M,
  GhostNGram.check_neverHalts c5114M c5114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5114t_closed)⟩
noncomputable def c5115M : Machine 4 := unpackMachine4 18696655217
noncomputable def c5115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccfff33bff2333bc33cfcb00d0fc80f100c3c31c3c4ff2
noncomputable def c5115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5115t⟩
theorem c5115t_closed : every (GhostNGram.checkLocal c5115M c5115S 1) c5115t.values = true := by
  decide +kernel
noncomputable def c5115 : VerifiedNonhalting4 := ⟨c5115M,
  GhostNGram.check_neverHalts c5115M c5115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5115t_closed)⟩
noncomputable def c5116M : Machine 4 := unpackMachine4 18699847217
noncomputable def c5116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfcb0f100c3c3103c4032
noncomputable def c5116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fcc33c038ccef33bc33
noncomputable def c5116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c5116tl c5116tr
noncomputable def c5116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5116t⟩
theorem c5116tl_closed : every (GhostNGram.checkLocal c5116M c5116S 1) c5116tl.values = true := by
  decide +kernel
theorem c5116tr_closed : every (GhostNGram.checkLocal c5116M c5116S 1) c5116tr.values = true := by
  decide +kernel
theorem c5116t_closed : every (GhostNGram.checkLocal c5116M c5116S 1) c5116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c5116tl c5116tr (by decide +kernel) c5116tl_closed c5116tr_closed
noncomputable def c5116 : VerifiedNonhalting4 := ⟨c5116M,
  GhostNGram.check_neverHalts c5116M c5116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5116t_closed)⟩
noncomputable def c5117M : Machine 4 := unpackMachine4 18703047217
noncomputable def c5117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffc33f338c33c0ffff2cfc8ff2c3c4030f0c40f10fc8cce
noncomputable def c5117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5117t⟩
theorem c5117t_closed : every (GhostNGram.checkLocal c5117M c5117S 1) c5117t.values = true := by
  decide +kernel
noncomputable def c5117 : VerifiedNonhalting4 := ⟨c5117M,
  GhostNGram.check_neverHalts c5117M c5117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5117t_closed)⟩
noncomputable def c5118M : Machine 4 := unpackMachine4 18709447257
noncomputable def c5118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffcceffc8ccef0cc3f203c70f1fc300300c30f0cf0c4ff2
noncomputable def c5118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5118t⟩
theorem c5118t_closed : every (GhostNGram.checkLocal c5118M c5118S 1) c5118t.values = true := by
  decide +kernel
noncomputable def c5118 : VerifiedNonhalting4 := ⟨c5118M,
  GhostNGram.check_neverHalts c5118M c5118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5118t_closed)⟩
noncomputable def c5119M : Machine 4 := unpackMachine4 18709447277
noncomputable def c5119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c80f1c3c40f23c33f0c00c030ccc33c31
noncomputable def c5119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccff333bccecfc8ff2ffcbc33
noncomputable def c5119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5119tl c5119tr
noncomputable def c5119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5119t⟩
theorem c5119tl_closed : every (GhostNGram.checkLocal c5119M c5119S 1) c5119tl.values = true := by
  decide +kernel
theorem c5119tr_closed : every (GhostNGram.checkLocal c5119M c5119S 1) c5119tr.values = true := by
  decide +kernel
theorem c5119t_closed : every (GhostNGram.checkLocal c5119M c5119S 1) c5119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5119tl c5119tr (by decide +kernel) c5119tl_closed c5119tr_closed
noncomputable def c5119 : VerifiedNonhalting4 := ⟨c5119M,
  GhostNGram.check_neverHalts c5119M c5119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5119t_closed)⟩
noncomputable def c5120M : Machine 4 := unpackMachine4 18709447337
noncomputable def c5120tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5a432818ade5a59b64003b696b448ad20000a04000000328101e202d2cb0078d9b4b2c000000006000005ad218000014b5a4700039696b44
noncomputable def c5120tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3c574b59f2c078dad258f000e000e25c003da438973c574b368f8f15800048300000194e0800048653823c560016898078800058f
noncomputable def c5120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2385777354457) c5120tl c5120tr
noncomputable def c5120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x14b59b4b1696b36802d2d6952cd000b690c0018000), (unpackWindows 4 3 5 0x1e278ac0038000), c5120t⟩
theorem c5120tl_closed : every (GhostNGram.checkLocal c5120M c5120S 2) c5120tl.values = true := by
  decide +kernel
theorem c5120tr_closed : every (GhostNGram.checkLocal c5120M c5120S 2) c5120tr.values = true := by
  decide +kernel
theorem c5120t_closed : every (GhostNGram.checkLocal c5120M c5120S 2) c5120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2385777354457) c5120tl c5120tr (by decide +kernel) c5120tl_closed c5120tr_closed
noncomputable def c5120 : VerifiedNonhalting4 := ⟨c5120M,
  GhostNGram.check_neverHalts c5120M c5120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5120t_closed)⟩
noncomputable def c5121M : Machine 4 := unpackMachine4 18709447377
noncomputable def c5121tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1da5a5a784000006538201db39ce744076da739d101db4b4e74407780b4b2c7ad20000a040005a7481c000000006000004e7481c00014b620700000003281
noncomputable def c5121tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf69d1b0c003d2d86c301de000163c0038003797000f39d1b0c003d2d3a36000e5a5b0f8003ce73a3600016c40e08ef58005a26000f69ce8d8ef58000483
noncomputable def c5121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82379650) c5121tl c5121tr
noncomputable def c5121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x14b60b4b5a749ce802d2969da739ce600140018000), (unpackWindows 4 3 5 0x1de77ac0038000), c5121t⟩
theorem c5121tl_closed : every (GhostNGram.checkLocal c5121M c5121S 2) c5121tl.values = true := by
  decide +kernel
theorem c5121tr_closed : every (GhostNGram.checkLocal c5121M c5121S 2) c5121tr.values = true := by
  decide +kernel
theorem c5121t_closed : every (GhostNGram.checkLocal c5121M c5121S 2) c5121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82379650) c5121tl c5121tr (by decide +kernel) c5121tl_closed c5121tr_closed
noncomputable def c5121 : VerifiedNonhalting4 := ⟨c5121M,
  GhostNGram.check_neverHalts c5121M c5121S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5121t_closed)⟩
noncomputable def c5122M : Machine 4 := unpackMachine4 18709447477
noncomputable def c5122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccfff3383f2333bc3333cbc3103c4f3c00c033cfcf3cf2
noncomputable def c5122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5122t⟩
theorem c5122t_closed : every (GhostNGram.checkLocal c5122M c5122S 1) c5122t.values = true := by
  decide +kernel
noncomputable def c5122 : VerifiedNonhalting4 := ⟨c5122M,
  GhostNGram.check_neverHalts c5122M c5122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5122t_closed)⟩
noncomputable def c5123M : Machine 4 := unpackMachine4 18715847217
noncomputable def c5123tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x118d1c780005a3471e00000194e08000468e38200016b38e08079da318d101e74b46344000000328100000000601ab4800028101e718c634407996968d9
noncomputable def c5123tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf68d26ec003d2d69bb01da000163c0038003697000f18d26ec003da31a4e000f4b469380039696b363b56001689807680b4b2e000f18c6938ed58000483
noncomputable def c5123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 86861598) c5123tl c5123tr
noncomputable def c5123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x14b58b4b5a348c6802d2968da318c6200140018000), (unpackWindows 4 3 5 0x1da76ac0038000), c5123t⟩
theorem c5123tl_closed : every (GhostNGram.checkLocal c5123M c5123S 2) c5123tl.values = true := by
  decide +kernel
theorem c5123tr_closed : every (GhostNGram.checkLocal c5123M c5123S 2) c5123tr.values = true := by
  decide +kernel
theorem c5123t_closed : every (GhostNGram.checkLocal c5123M c5123S 2) c5123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 86861598) c5123tl c5123tr (by decide +kernel) c5123tl_closed c5123tr_closed
noncomputable def c5123 : VerifiedNonhalting4 := ⟨c5123M,
  GhostNGram.check_neverHalts c5123M c5123S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5123t_closed)⟩
noncomputable def c5124M : Machine 4 := unpackMachine4 18725447237
noncomputable def c5124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c43f203c70f133c4cccf33300c00c3030f033c31
noncomputable def c5124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfffffbc33f0fc3fecff8cfe3fcbff2f3f8ffe
noncomputable def c5124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5124tl c5124tr
noncomputable def c5124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5124t⟩
theorem c5124tl_closed : every (GhostNGram.checkLocal c5124M c5124S 1) c5124tl.values = true := by
  decide +kernel
theorem c5124tr_closed : every (GhostNGram.checkLocal c5124M c5124S 1) c5124tr.values = true := by
  decide +kernel
theorem c5124t_closed : every (GhostNGram.checkLocal c5124M c5124S 1) c5124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5124tl c5124tr (by decide +kernel) c5124tl_closed c5124tr_closed
noncomputable def c5124 : VerifiedNonhalting4 := ⟨c5124M,
  GhostNGram.check_neverHalts c5124M c5124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5124t_closed)⟩
noncomputable def c5125M : Machine 4 := unpackMachine4 18725447257
noncomputable def c5125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33ffcfe0fc8cfef0cc0f133cb03100c3c0cf0c7cf2
noncomputable def c5125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5125t⟩
theorem c5125t_closed : every (GhostNGram.checkLocal c5125M c5125S 1) c5125t.values = true := by
  decide +kernel
noncomputable def c5125 : VerifiedNonhalting4 := ⟨c5125M,
  GhostNGram.check_neverHalts c5125M c5125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5125t_closed)⟩
noncomputable def c5126M : Machine 4 := unpackMachine4 18725447277
noncomputable def c5126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcb0320fc80f100c3c0cf0c70f1
noncomputable def c5126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fcc33ffc8cfef3fbc33
noncomputable def c5126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c5126tl c5126tr
noncomputable def c5126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5126t⟩
theorem c5126tl_closed : every (GhostNGram.checkLocal c5126M c5126S 1) c5126tl.values = true := by
  decide +kernel
theorem c5126tr_closed : every (GhostNGram.checkLocal c5126M c5126S 1) c5126tr.values = true := by
  decide +kernel
theorem c5126t_closed : every (GhostNGram.checkLocal c5126M c5126S 1) c5126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c5126tl c5126tr (by decide +kernel) c5126tl_closed c5126tr_closed
noncomputable def c5126 : VerifiedNonhalting4 := ⟨c5126M,
  GhostNGram.check_neverHalts c5126M c5126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5126t_closed)⟩
noncomputable def c5127M : Machine 4 := unpackMachine4 18725447297
noncomputable def c5127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcb0f10fcb3f230c7c3100c0c0cf0300f1
noncomputable def c5127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cfc3f33ffcfe03fb0fe33fb033
noncomputable def c5127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c5127tl c5127tr
noncomputable def c5127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5127t⟩
theorem c5127tl_closed : every (GhostNGram.checkLocal c5127M c5127S 1) c5127tl.values = true := by
  decide +kernel
theorem c5127tr_closed : every (GhostNGram.checkLocal c5127M c5127S 1) c5127tr.values = true := by
  decide +kernel
theorem c5127t_closed : every (GhostNGram.checkLocal c5127M c5127S 1) c5127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c5127tl c5127tr (by decide +kernel) c5127tl_closed c5127tr_closed
noncomputable def c5127 : VerifiedNonhalting4 := ⟨c5127M,
  GhostNGram.check_neverHalts c5127M c5127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5127t_closed)⟩
noncomputable def c5128M : Machine 4 := unpackMachine4 18725447337
noncomputable def c5128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fccff33fbcfef0cfc3103c4c0c00c000cf0303f2
noncomputable def c5128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5128t⟩
theorem c5128t_closed : every (GhostNGram.checkLocal c5128M c5128S 1) c5128t.values = true := by
  decide +kernel
noncomputable def c5128 : VerifiedNonhalting4 := ⟨c5128M,
  GhostNGram.check_neverHalts c5128M c5128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5128t_closed)⟩
noncomputable def c5129M : Machine 4 := unpackMachine4 18725447397
noncomputable def c5129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f33ffcfef0ccc3f03c43f200c3c0cf0c4cfe
noncomputable def c5129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5129t⟩
theorem c5129t_closed : every (GhostNGram.checkLocal c5129M c5129S 1) c5129t.values = true := by
  decide +kernel
noncomputable def c5129 : VerifiedNonhalting4 := ⟨c5129M,
  GhostNGram.check_neverHalts c5129M c5129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5129t_closed)⟩
noncomputable def c5130M : Machine 4 := unpackMachine4 18725447457
noncomputable def c5130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffcfef0cfc3f03c43f200c3c3cf0c4cfe
noncomputable def c5130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5130t⟩
theorem c5130t_closed : every (GhostNGram.checkLocal c5130M c5130S 1) c5130t.values = true := by
  decide +kernel
noncomputable def c5130 : VerifiedNonhalting4 := ⟨c5130M,
  GhostNGram.check_neverHalts c5130M c5130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5130t_closed)⟩
noncomputable def c5131M : Machine 4 := unpackMachine4 18725447477
noncomputable def c5131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f33fccfef3fbc3303c7c3200c3c3cf0c43f2
noncomputable def c5131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5131t⟩
theorem c5131t_closed : every (GhostNGram.checkLocal c5131M c5131S 1) c5131t.values = true := by
  decide +kernel
noncomputable def c5131 : VerifiedNonhalting4 := ⟨c5131M,
  GhostNGram.check_neverHalts c5131M c5131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5131t_closed)⟩
noncomputable def c5132M : Machine 4 := unpackMachine4 18725447497
noncomputable def c5132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffcfef0cfc3f03c43f200c3c3cf0c4cfe
noncomputable def c5132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5132t⟩
theorem c5132t_closed : every (GhostNGram.checkLocal c5132M c5132S 1) c5132t.values = true := by
  decide +kernel
noncomputable def c5132 : VerifiedNonhalting4 := ⟨c5132M,
  GhostNGram.check_neverHalts c5132M c5132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5132t_closed)⟩
noncomputable def c5133M : Machine 4 := unpackMachine4 18725447537
noncomputable def c5133tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4ffcfff3c3133f3cfc00c03f0f0f03fc
noncomputable def c5133tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc330fc8cfef3fbc3f
noncomputable def c5133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c5133tl c5133tr
noncomputable def c5133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5133t⟩
theorem c5133tl_closed : every (GhostNGram.checkLocal c5133M c5133S 1) c5133tl.values = true := by
  decide +kernel
theorem c5133tr_closed : every (GhostNGram.checkLocal c5133M c5133S 1) c5133tr.values = true := by
  decide +kernel
theorem c5133t_closed : every (GhostNGram.checkLocal c5133M c5133S 1) c5133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c5133tl c5133tr (by decide +kernel) c5133tl_closed c5133tr_closed
noncomputable def c5133 : VerifiedNonhalting4 := ⟨c5133M,
  GhostNGram.check_neverHalts c5133M c5133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5133t_closed)⟩
noncomputable def c5134M : Machine 4 := unpackMachine4 18725447577
noncomputable def c5134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffcfef0cfc3f03c43f200c3c3cf0c4cfe
noncomputable def c5134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5134t⟩
theorem c5134t_closed : every (GhostNGram.checkLocal c5134M c5134S 1) c5134t.values = true := by
  decide +kernel
noncomputable def c5134 : VerifiedNonhalting4 := ⟨c5134M,
  GhostNGram.check_neverHalts c5134M c5134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5134t_closed)⟩
noncomputable def c5135M : Machine 4 := unpackMachine4 18725447597
noncomputable def c5135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffcfef0cfc3f03c43f200c3c3cf0c4cfe
noncomputable def c5135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5135t⟩
theorem c5135t_closed : every (GhostNGram.checkLocal c5135M c5135S 1) c5135t.values = true := by
  decide +kernel
noncomputable def c5135 : VerifiedNonhalting4 := ⟨c5135M,
  GhostNGram.check_neverHalts c5135M c5135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5135t_closed)⟩
noncomputable def c5136M : Machine 4 := unpackMachine4 18731847217
noncomputable def c5136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f33fccfef3fbc33f0c83f200c3c3103c7c3e
noncomputable def c5136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5136t⟩
theorem c5136t_closed : every (GhostNGram.checkLocal c5136M c5136S 1) c5136t.values = true := by
  decide +kernel
noncomputable def c5136 : VerifiedNonhalting4 := ⟨c5136M,
  GhostNGram.check_neverHalts c5136M c5136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5136t_closed)⟩
noncomputable def c5137M : Machine 4 := unpackMachine4 18735047217
noncomputable def c5137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff3fbc33f0fc3f200c3c3103c4cfe
noncomputable def c5137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5137t⟩
theorem c5137t_closed : every (GhostNGram.checkLocal c5137M c5137S 1) c5137t.values = true := by
  decide +kernel
noncomputable def c5137 : VerifiedNonhalting4 := ⟨c5137M,
  GhostNGram.check_neverHalts c5137M c5137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5137t_closed)⟩
noncomputable def c5138M : Machine 4 := unpackMachine4 18741447237
noncomputable def c5138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4fccff33c31c3303cc00c000c03333cc
noncomputable def c5138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc33f0fccffffc8cfe0fcb3f23fcbcfe
noncomputable def c5138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c5138tl c5138tr
noncomputable def c5138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5138t⟩
theorem c5138tl_closed : every (GhostNGram.checkLocal c5138M c5138S 1) c5138tl.values = true := by
  decide +kernel
theorem c5138tr_closed : every (GhostNGram.checkLocal c5138M c5138S 1) c5138tr.values = true := by
  decide +kernel
theorem c5138t_closed : every (GhostNGram.checkLocal c5138M c5138S 1) c5138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c5138tl c5138tr (by decide +kernel) c5138tl_closed c5138tr_closed
noncomputable def c5138 : VerifiedNonhalting4 := ⟨c5138M,
  GhostNGram.check_neverHalts c5138M c5138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5138t_closed)⟩
noncomputable def c5139M : Machine 4 := unpackMachine4 18741447297
noncomputable def c5139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc80f1c3c43f23f33fcc00c03cccf33c31
noncomputable def c5139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0ffc3fccfff0ccc3fffc8cfef3fbc3f
noncomputable def c5139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c5139tl c5139tr
noncomputable def c5139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5139t⟩
theorem c5139tl_closed : every (GhostNGram.checkLocal c5139M c5139S 1) c5139tl.values = true := by
  decide +kernel
theorem c5139tr_closed : every (GhostNGram.checkLocal c5139M c5139S 1) c5139tr.values = true := by
  decide +kernel
theorem c5139t_closed : every (GhostNGram.checkLocal c5139M c5139S 1) c5139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c5139tl c5139tr (by decide +kernel) c5139tl_closed c5139tr_closed
noncomputable def c5139 : VerifiedNonhalting4 := ⟨c5139M,
  GhostNGram.check_neverHalts c5139M c5139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5139t_closed)⟩
noncomputable def c5140M : Machine 4 := unpackMachine4 18741447337
noncomputable def c5140tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5a432818ade5ad9b64003b6b6b448ad20000a04000000328101e202d6cb0078d9b5b2c000000006000005ad218000015b5a47000396b6b44
noncomputable def c5140tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3c575b59f2c078dad258f000e000e25c003da438973c575b36af8f15800048300000194e0800048653823c560016a98078800058f
noncomputable def c5140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2385777485529) c5140tl c5140tr
noncomputable def c5140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x15b59b5b16b6b36a02d6d6956cd000b690c0018000), (unpackWindows 4 3 5 0x1e278ac0038000), c5140t⟩
theorem c5140tl_closed : every (GhostNGram.checkLocal c5140M c5140S 2) c5140tl.values = true := by
  decide +kernel
theorem c5140tr_closed : every (GhostNGram.checkLocal c5140M c5140S 2) c5140tr.values = true := by
  decide +kernel
theorem c5140t_closed : every (GhostNGram.checkLocal c5140M c5140S 2) c5140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2385777485529) c5140tl c5140tr (by decide +kernel) c5140tl_closed c5140tr_closed
noncomputable def c5140 : VerifiedNonhalting4 := ⟨c5140M,
  GhostNGram.check_neverHalts c5140M c5140S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5140t_closed)⟩
noncomputable def c5141M : Machine 4 := unpackMachine4 18741447477
noncomputable def c5141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fccff33fbcfef0cfc3103c4ffc00c03fcfff03f2
noncomputable def c5141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5141t⟩
theorem c5141t_closed : every (GhostNGram.checkLocal c5141M c5141S 1) c5141t.values = true := by
  decide +kernel
noncomputable def c5141 : VerifiedNonhalting4 := ⟨c5141M,
  GhostNGram.check_neverHalts c5141M c5141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5141t_closed)⟩
noncomputable def c5142M : Machine 4 := unpackMachine4 18741447497
noncomputable def c5142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3333fbcfef0ffc3103c4ffc00c03fcfff03f2
noncomputable def c5142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5142t⟩
theorem c5142t_closed : every (GhostNGram.checkLocal c5142M c5142S 1) c5142t.values = true := by
  decide +kernel
noncomputable def c5142 : VerifiedNonhalting4 := ⟨c5142M,
  GhostNGram.check_neverHalts c5142M c5142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5142t_closed)⟩
noncomputable def c5143M : Machine 4 := unpackMachine4 18741447537
noncomputable def c5143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc7c3103c4ffc00c03f00ff3ffc
noncomputable def c5143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f33fbcfef0cccff
noncomputable def c5143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5143tl c5143tr
noncomputable def c5143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5143t⟩
theorem c5143tl_closed : every (GhostNGram.checkLocal c5143M c5143S 1) c5143tl.values = true := by
  decide +kernel
theorem c5143tr_closed : every (GhostNGram.checkLocal c5143M c5143S 1) c5143tr.values = true := by
  decide +kernel
theorem c5143t_closed : every (GhostNGram.checkLocal c5143M c5143S 1) c5143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5143tl c5143tr (by decide +kernel) c5143tl_closed c5143tr_closed
noncomputable def c5143 : VerifiedNonhalting4 := ⟨c5143M,
  GhostNGram.check_neverHalts c5143M c5143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5143t_closed)⟩
noncomputable def c5144M : Machine 4 := unpackMachine4 18741447577
noncomputable def c5144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f80f10fc43f23ff3ffc00c03f00ff3c31
noncomputable def c5144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc330ff8ffefffbc3f
noncomputable def c5144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c5144tl c5144tr
noncomputable def c5144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5144t⟩
theorem c5144tl_closed : every (GhostNGram.checkLocal c5144M c5144S 1) c5144tl.values = true := by
  decide +kernel
theorem c5144tr_closed : every (GhostNGram.checkLocal c5144M c5144S 1) c5144tr.values = true := by
  decide +kernel
theorem c5144t_closed : every (GhostNGram.checkLocal c5144M c5144S 1) c5144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c5144tl c5144tr (by decide +kernel) c5144tl_closed c5144tr_closed
noncomputable def c5144 : VerifiedNonhalting4 := ⟨c5144M,
  GhostNGram.check_neverHalts c5144M c5144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5144t_closed)⟩
noncomputable def c5145M : Machine 4 := unpackMachine4 18741447597
noncomputable def c5145tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0333c0fc03f23c3fbf0fefcff3f031000c033fc3cff000f1
noncomputable def c5145tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc0fff0fffcffff0cffcf3ff0c3fcf0fffc3fff3ff
noncomputable def c5145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c5145tl c5145tr
noncomputable def c5145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c5145t⟩
theorem c5145tl_closed : every (GhostNGram.checkLocal c5145M c5145S 2) c5145tl.values = true := by
  decide +kernel
theorem c5145tr_closed : every (GhostNGram.checkLocal c5145M c5145S 2) c5145tr.values = true := by
  decide +kernel
theorem c5145t_closed : every (GhostNGram.checkLocal c5145M c5145S 2) c5145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c5145tl c5145tr (by decide +kernel) c5145tl_closed c5145tr_closed
noncomputable def c5145 : VerifiedNonhalting4 := ⟨c5145M,
  GhostNGram.check_neverHalts c5145M c5145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5145t_closed)⟩
noncomputable def c5146M : Machine 4 := unpackMachine4 18747847217
noncomputable def c5146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffff0ffffef0cccff0ff8cfef3f80f100c3c310fc8ffe
noncomputable def c5146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5146t⟩
theorem c5146t_closed : every (GhostNGram.checkLocal c5146M c5146S 1) c5146t.values = true := by
  decide +kernel
noncomputable def c5146 : VerifiedNonhalting4 := ⟨c5146M,
  GhostNGram.check_neverHalts c5146M c5146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5146t_closed)⟩
noncomputable def c5147M : Machine 4 := unpackMachine4 18751047217
noncomputable def c5147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0ffccfef3f80f100c3c310fcbc33
noncomputable def c5147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5147t⟩
theorem c5147t_closed : every (GhostNGram.checkLocal c5147M c5147S 1) c5147t.values = true := by
  decide +kernel
noncomputable def c5147 : VerifiedNonhalting4 := ⟨c5147M,
  GhostNGram.check_neverHalts c5147M c5147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5147t_closed)⟩
noncomputable def c5148M : Machine 4 := unpackMachine4 18754247217
noncomputable def c5148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcfff0cfc3ff0c803003c43f2
noncomputable def c5148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5148t⟩
theorem c5148t_closed : every (GhostNGram.checkLocal c5148M c5148S 1) c5148t.values = true := by
  decide +kernel
noncomputable def c5148 : VerifiedNonhalting4 := ⟨c5148M,
  GhostNGram.check_neverHalts c5148M c5148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5148t_closed)⟩
noncomputable def c5149M : Machine 4 := unpackMachine4 18946247237
noncomputable def c5149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0ccff2ffcbc3f0fc80f1c3c4ccc00c300cf3333f2
noncomputable def c5149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5149t⟩
theorem c5149t_closed : every (GhostNGram.checkLocal c5149M c5149S 1) c5149t.values = true := by
  decide +kernel
noncomputable def c5149 : VerifiedNonhalting4 := ⟨c5149M,
  GhostNGram.check_neverHalts c5149M c5149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5149t_closed)⟩
noncomputable def c5150M : Machine 4 := unpackMachine4 18946255257
noncomputable def c5150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0ccff2ffcbc3f0fcb0f1c037ccc00c0ccc03c73f2
noncomputable def c5150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5150t⟩
theorem c5150t_closed : every (GhostNGram.checkLocal c5150M c5150S 1) c5150t.values = true := by
  decide +kernel
noncomputable def c5150 : VerifiedNonhalting4 := ⟨c5150M,
  GhostNGram.check_neverHalts c5150M c5150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5150t_closed)⟩
noncomputable def c5151M : Machine 4 := unpackMachine4 18946271257
noncomputable def c5151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300d03c70f10034ccc00c00ccc333ccc
noncomputable def c5151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cfc3f33ffff20fcb3f23fc8c33
noncomputable def c5151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c5151tl c5151tr
noncomputable def c5151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5151t⟩
theorem c5151tl_closed : every (GhostNGram.checkLocal c5151M c5151S 1) c5151tl.values = true := by
  decide +kernel
theorem c5151tr_closed : every (GhostNGram.checkLocal c5151M c5151S 1) c5151tr.values = true := by
  decide +kernel
theorem c5151t_closed : every (GhostNGram.checkLocal c5151M c5151S 1) c5151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c5151tl c5151tr (by decide +kernel) c5151tl_closed c5151tr_closed
noncomputable def c5151 : VerifiedNonhalting4 := ⟨c5151M,
  GhostNGram.check_neverHalts c5151M c5151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5151t_closed)⟩
noncomputable def c5152M : Machine 4 := unpackMachine4 18946295257
noncomputable def c5152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f1ff300f1f333f0c3330fcc0c30f30fcc3c3000c0c300cc0f0c
noncomputable def c5152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfffcfccfff3cfc33fccfc3f3fcbccd0fcb0cdcc340cd3337ff2
noncomputable def c5152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c5152tl c5152tr
noncomputable def c5152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c5152t⟩
theorem c5152tl_closed : every (GhostNGram.checkLocal c5152M c5152S 1) c5152tl.values = true := by
  decide +kernel
theorem c5152tr_closed : every (GhostNGram.checkLocal c5152M c5152S 1) c5152tr.values = true := by
  decide +kernel
theorem c5152t_closed : every (GhostNGram.checkLocal c5152M c5152S 1) c5152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c5152tl c5152tr (by decide +kernel) c5152tl_closed c5152tr_closed
noncomputable def c5152 : VerifiedNonhalting4 := ⟨c5152M,
  GhostNGram.check_neverHalts c5152M c5152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5152t_closed)⟩
noncomputable def c5153M : Machine 4 := unpackMachine4 18946319257
noncomputable def c5153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300d03c43f10034ccc00c00f00333ccc
noncomputable def c5153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f00ccc33f0cccff
noncomputable def c5153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5153tl c5153tr
noncomputable def c5153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5153t⟩
theorem c5153tl_closed : every (GhostNGram.checkLocal c5153M c5153S 1) c5153tl.values = true := by
  decide +kernel
theorem c5153tr_closed : every (GhostNGram.checkLocal c5153M c5153S 1) c5153tr.values = true := by
  decide +kernel
theorem c5153t_closed : every (GhostNGram.checkLocal c5153M c5153S 1) c5153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5153tl c5153tr (by decide +kernel) c5153tl_closed c5153tr_closed
noncomputable def c5153 : VerifiedNonhalting4 := ⟨c5153M,
  GhostNGram.check_neverHalts c5153M c5153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5153t_closed)⟩
noncomputable def c5154M : Machine 4 := unpackMachine4 18946351257
noncomputable def c5154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccffffcb3f23fcbc3330cb0f1c0f7ccc00c0ccc03c43f2
noncomputable def c5154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5154t⟩
theorem c5154t_closed : every (GhostNGram.checkLocal c5154M c5154S 1) c5154t.values = true := by
  decide +kernel
noncomputable def c5154 : VerifiedNonhalting4 := ⟨c5154M,
  GhostNGram.check_neverHalts c5154M c5154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5154t_closed)⟩
noncomputable def c5155M : Machine 4 := unpackMachine4 18946375257
noncomputable def c5155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10fc4fccf3303ccff30ff0ffc3cf000c0cf00fc0ccc
noncomputable def c5155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfff0cfc3ff3fcffdfff43fd03f70fdcff43f2
noncomputable def c5155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c5155tl c5155tr
noncomputable def c5155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5155t⟩
theorem c5155tl_closed : every (GhostNGram.checkLocal c5155M c5155S 1) c5155tl.values = true := by
  decide +kernel
theorem c5155tr_closed : every (GhostNGram.checkLocal c5155M c5155S 1) c5155tr.values = true := by
  decide +kernel
theorem c5155t_closed : every (GhostNGram.checkLocal c5155M c5155S 1) c5155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c5155tl c5155tr (by decide +kernel) c5155tl_closed c5155tr_closed
noncomputable def c5155 : VerifiedNonhalting4 := ⟨c5155M,
  GhostNGram.check_neverHalts c5155M c5155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5155t_closed)⟩
noncomputable def c5156M : Machine 4 := unpackMachine4 18946399257
noncomputable def c5156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd0ff703d03c43f103f43cc3f30ccc00c03f0f333fcc
noncomputable def c5156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fc3f33fcccf30fcbc33f3cfff3
noncomputable def c5156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c5156tl c5156tr
noncomputable def c5156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5156t⟩
theorem c5156tl_closed : every (GhostNGram.checkLocal c5156M c5156S 1) c5156tl.values = true := by
  decide +kernel
theorem c5156tr_closed : every (GhostNGram.checkLocal c5156M c5156S 1) c5156tr.values = true := by
  decide +kernel
theorem c5156t_closed : every (GhostNGram.checkLocal c5156M c5156S 1) c5156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c5156tl c5156tr (by decide +kernel) c5156tl_closed c5156tr_closed
noncomputable def c5156 : VerifiedNonhalting4 := ⟨c5156M,
  GhostNGram.check_neverHalts c5156M c5156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5156t_closed)⟩
noncomputable def c5157M : Machine 4 := unpackMachine4 18952647277
noncomputable def c5157tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3c40f2c3c803100c0cccf3300f1
noncomputable def c5157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc333fcbff2c038c3f
noncomputable def c5157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5157tl c5157tr
noncomputable def c5157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5157t⟩
theorem c5157tl_closed : every (GhostNGram.checkLocal c5157M c5157S 1) c5157tl.values = true := by
  decide +kernel
theorem c5157tr_closed : every (GhostNGram.checkLocal c5157M c5157S 1) c5157tr.values = true := by
  decide +kernel
theorem c5157t_closed : every (GhostNGram.checkLocal c5157M c5157S 1) c5157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5157tl c5157tr (by decide +kernel) c5157tl_closed c5157tr_closed
noncomputable def c5157 : VerifiedNonhalting4 := ⟨c5157M,
  GhostNGram.check_neverHalts c5157M c5157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5157t_closed)⟩
noncomputable def c5158M : Machine 4 := unpackMachine4 18959047277
noncomputable def c5158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc038ff2ffc83f23fc7ff1cfc83f103c70f1333003003c30f0f3333f1
noncomputable def c5158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3fff0ffc3330fffcecf38fce00cc0ff
noncomputable def c5158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c5158tl c5158tr
noncomputable def c5158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c5158t⟩
theorem c5158tl_closed : every (GhostNGram.checkLocal c5158M c5158S 1) c5158tl.values = true := by
  decide +kernel
theorem c5158tr_closed : every (GhostNGram.checkLocal c5158M c5158S 1) c5158tr.values = true := by
  decide +kernel
theorem c5158t_closed : every (GhostNGram.checkLocal c5158M c5158S 1) c5158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c5158tl c5158tr (by decide +kernel) c5158tl_closed c5158tr_closed
noncomputable def c5158 : VerifiedNonhalting4 := ⟨c5158M,
  GhostNGram.check_neverHalts c5158M c5158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5158t_closed)⟩
noncomputable def c5159M : Machine 4 := unpackMachine4 18975047277
noncomputable def c5159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xe03c43f10fc8ccc00c00f00333ccc
noncomputable def c5159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f00ccc33f0cccff
noncomputable def c5159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c5159tl c5159tr
noncomputable def c5159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5159t⟩
theorem c5159tl_closed : every (GhostNGram.checkLocal c5159M c5159S 1) c5159tl.values = true := by
  decide +kernel
theorem c5159tr_closed : every (GhostNGram.checkLocal c5159M c5159S 1) c5159tr.values = true := by
  decide +kernel
theorem c5159t_closed : every (GhostNGram.checkLocal c5159M c5159S 1) c5159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c5159tl c5159tr (by decide +kernel) c5159tl_closed c5159tr_closed
noncomputable def c5159 : VerifiedNonhalting4 := ⟨c5159M,
  GhostNGram.check_neverHalts c5159M c5159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5159t_closed)⟩
noncomputable def c5160M : Machine 4 := unpackMachine4 19007047277
noncomputable def c5160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfec3f83f203c43f1c0f83cc3f30ccc00c03f0f333fcc
noncomputable def c5160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fc3f33fcccf3cffbc33f3cfff3
noncomputable def c5160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c5160tl c5160tr
noncomputable def c5160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5160t⟩
theorem c5160tl_closed : every (GhostNGram.checkLocal c5160M c5160S 1) c5160tl.values = true := by
  decide +kernel
theorem c5160tr_closed : every (GhostNGram.checkLocal c5160M c5160S 1) c5160tr.values = true := by
  decide +kernel
theorem c5160t_closed : every (GhostNGram.checkLocal c5160M c5160S 1) c5160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c5160tl c5160tr (by decide +kernel) c5160tl_closed c5160tr_closed
noncomputable def c5160 : VerifiedNonhalting4 := ⟨c5160M,
  GhostNGram.check_neverHalts c5160M c5160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5160t_closed)⟩
noncomputable def c5161M : Machine 4 := unpackMachine4 18946247337
noncomputable def c5161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfccff33f0c3333cccf03030c00c000c3030f0c
noncomputable def c5161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcfff3cfff30fcbc33fccfc3f
noncomputable def c5161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c5161tl c5161tr
noncomputable def c5161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5161t⟩
theorem c5161tl_closed : every (GhostNGram.checkLocal c5161M c5161S 1) c5161tl.values = true := by
  decide +kernel
theorem c5161tr_closed : every (GhostNGram.checkLocal c5161M c5161S 1) c5161tr.values = true := by
  decide +kernel
theorem c5161t_closed : every (GhostNGram.checkLocal c5161M c5161S 1) c5161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c5161tl c5161tr (by decide +kernel) c5161tl_closed c5161tr_closed
noncomputable def c5161 : VerifiedNonhalting4 := ⟨c5161M,
  GhostNGram.check_neverHalts c5161M c5161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5161t_closed)⟩
noncomputable def c5162M : Machine 4 := unpackMachine4 18946263357
noncomputable def c5162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccffffc83f23fcbc333c370f10c37ccc00c0ccc03c7f0d
noncomputable def c5162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5162t⟩
theorem c5162t_closed : every (GhostNGram.checkLocal c5162M c5162S 1) c5162t.values = true := by
  decide +kernel
noncomputable def c5162 : VerifiedNonhalting4 := ⟨c5162M,
  GhostNGram.check_neverHalts c5162M c5162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5162t_closed)⟩
noncomputable def c5163M : Machine 4 := unpackMachine4 18946271357
noncomputable def c5163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cb30d3c37f0d03c70f100c0cccf33030d
noncomputable def c5163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ffff20fcb3f23fcbc33
noncomputable def c5163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c5163tl c5163tr
noncomputable def c5163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5163t⟩
theorem c5163tl_closed : every (GhostNGram.checkLocal c5163M c5163S 1) c5163tl.values = true := by
  decide +kernel
theorem c5163tr_closed : every (GhostNGram.checkLocal c5163M c5163S 1) c5163tr.values = true := by
  decide +kernel
theorem c5163t_closed : every (GhostNGram.checkLocal c5163M c5163S 1) c5163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c5163tl c5163tr (by decide +kernel) c5163tl_closed c5163tr_closed
noncomputable def c5163 : VerifiedNonhalting4 := ⟨c5163M,
  GhostNGram.check_neverHalts c5163M c5163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5163t_closed)⟩
noncomputable def c5164M : Machine 4 := unpackMachine4 18946279357
noncomputable def c5164t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3fc03fffc0ccc0f33c0fc330d03f34f0cc000c033f0003c403f2
noncomputable def c5164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c5164t⟩
theorem c5164t_closed : every (GhostNGram.checkLocal c5164M c5164S 2) c5164t.values = true := by
  decide +kernel
noncomputable def c5164 : VerifiedNonhalting4 := ⟨c5164M,
  GhostNGram.check_neverHalts c5164M c5164S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5164t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
