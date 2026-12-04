import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part135
noncomputable def c2745M : Machine 4 := unpackMachine4 17902675217
noncomputable def c2745t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0fbc3333fc3fd00c0cf00304332
noncomputable def c2745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2745t⟩
theorem c2745t_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745t.values = true := by
  decide +kernel
noncomputable def c2745 : VerifiedNonhalting4 := ⟨c2745M,
  GhostNGram.check_neverHalts c2745M c2745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2745t_closed)⟩
noncomputable def c2746M : Machine 4 := unpackMachine4 16693075297
noncomputable def c2746tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff73fdc304cfdf3f4cccf330cf000c3c30f3c00c1
noncomputable def c2746tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0fb03ff0ff3323ccbc32fff4c320ccbf32
noncomputable def c2746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2746tl c2746tr
noncomputable def c2746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2746t⟩
theorem c2746tl_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746tl.values = true := by
  decide +kernel
theorem c2746tr_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746tr.values = true := by
  decide +kernel
theorem c2746t_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2746tl c2746tr (by decide +kernel) c2746tl_closed c2746tr_closed
noncomputable def c2746 : VerifiedNonhalting4 := ⟨c2746M,
  GhostNGram.check_neverHalts c2746M c2746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2746t_closed)⟩
noncomputable def c2747M : Machine 4 := unpackMachine4 16693075397
noncomputable def c2747tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40c133f7cfdf030ccc00c3c3033c3ccc
noncomputable def c2747tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc33f3cfff3ff0f8c3f0cc8cf2f3cbc3f
noncomputable def c2747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2747tl c2747tr
noncomputable def c2747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2747t⟩
theorem c2747tl_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747tl.values = true := by
  decide +kernel
theorem c2747tr_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747tr.values = true := by
  decide +kernel
theorem c2747t_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2747tl c2747tr (by decide +kernel) c2747tl_closed c2747tr_closed
noncomputable def c2747 : VerifiedNonhalting4 := ⟨c2747M,
  GhostNGram.check_neverHalts c2747M c2747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2747t_closed)⟩
noncomputable def c2748M : Machine 4 := unpackMachine4 16693075497
noncomputable def c2748t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccff0cc83fdf0cbc3e33f7cfc0304cf000c3c3033f3cfd
noncomputable def c2748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2748t⟩
theorem c2748t_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748t.values = true := by
  decide +kernel
noncomputable def c2748 : VerifiedNonhalting4 := ⟨c2748M,
  GhostNGram.check_neverHalts c2748M c2748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2748t_closed)⟩
noncomputable def c2749M : Machine 4 := unpackMachine4 16696275217
noncomputable def c2749t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fccfff0c8332f0f8cfdf3f4cf000c3c3003043fd
noncomputable def c2749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2749t⟩
theorem c2749t_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749t.values = true := by
  decide +kernel
noncomputable def c2749 : VerifiedNonhalting4 := ⟨c2749M,
  GhostNGram.check_neverHalts c2749M c2749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2749t_closed)⟩
noncomputable def c2750M : Machine 4 := unpackMachine4 16699475257
noncomputable def c2750tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0cbf032fc3f7c0fd3c3f403fd00304f3ccfcf3030f0000c3f0300cf30c0fd
noncomputable def c2750tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0fc30fff0ff803fe30ffb303f0c3fbfff23c0fb3ff203fc83ff23ffcb30fe
noncomputable def c2750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2750tl c2750tr
noncomputable def c2750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2750t⟩
theorem c2750tl_closed : every (GhostNGram.checkLocal c2750M c2750S 2) c2750tl.values = true := by
  decide +kernel
theorem c2750tr_closed : every (GhostNGram.checkLocal c2750M c2750S 2) c2750tr.values = true := by
  decide +kernel
theorem c2750t_closed : every (GhostNGram.checkLocal c2750M c2750S 2) c2750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2750tl c2750tr (by decide +kernel) c2750tl_closed c2750tr_closed
noncomputable def c2750 : VerifiedNonhalting4 := ⟨c2750M,
  GhostNGram.check_neverHalts c2750M c2750S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2750t_closed)⟩
noncomputable def c2751M : Machine 4 := unpackMachine4 16699475297
noncomputable def c2751tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcc0304cccf330fccf3c0ff000c3c3033c3ff0
noncomputable def c2751tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323cc8c32f0c8332cff4ffd33f7cfd0ff7ffd
noncomputable def c2751tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c2751tll c2751tlr
noncomputable def c2751trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe0ff80fec3f8cfeffc8c3e0fcb3f23fcbc3e
noncomputable def c2751trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcffcffcffff0ff0ff3ffbffec0fccff
noncomputable def c2751tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c2751trl c2751trr
noncomputable def c2751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2751tl c2751tr
noncomputable def c2751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2751t⟩
theorem c2751tll_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751tll.values = true := by
  decide +kernel
theorem c2751tlr_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751tlr.values = true := by
  decide +kernel
theorem c2751tl_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c2751tll c2751tlr (by decide +kernel) c2751tll_closed c2751tlr_closed
theorem c2751trl_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751trl.values = true := by
  decide +kernel
theorem c2751trr_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751trr.values = true := by
  decide +kernel
theorem c2751tr_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c2751trl c2751trr (by decide +kernel) c2751trl_closed c2751trr_closed
theorem c2751t_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2751tl c2751tr (by decide +kernel) c2751tl_closed c2751tr_closed
noncomputable def c2751 : VerifiedNonhalting4 := ⟨c2751M,
  GhostNGram.check_neverHalts c2751M c2751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2751t_closed)⟩
noncomputable def c2752M : Machine 4 := unpackMachine4 16699475457
noncomputable def c2752t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3fc03fefc0fcf03e00cc80ff20c3f803fd3c3f7f0fd0cff00030fc0c030f000307f032
noncomputable def c2752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2752t⟩
theorem c2752t_closed : every (GhostNGram.checkLocal c2752M c2752S 2) c2752t.values = true := by
  decide +kernel
noncomputable def c2752 : VerifiedNonhalting4 := ⟨c2752M,
  GhostNGram.check_neverHalts c2752M c2752S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2752t_closed)⟩
noncomputable def c2753M : Machine 4 := unpackMachine4 16699475497
noncomputable def c2753tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c833233f7cfd0ff4cfc3ff0cf000c3c303fc00c1
noncomputable def c2753tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff0ff8ffef0f8cfef3fbffe
noncomputable def c2753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2753tl c2753tr
noncomputable def c2753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2753t⟩
theorem c2753tl_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753tl.values = true := by
  decide +kernel
theorem c2753tr_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753tr.values = true := by
  decide +kernel
theorem c2753t_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2753tl c2753tr (by decide +kernel) c2753tl_closed c2753tr_closed
noncomputable def c2753 : VerifiedNonhalting4 := ⟨c2753M,
  GhostNGram.check_neverHalts c2753M c2753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2753t_closed)⟩
noncomputable def c2754M : Machine 4 := unpackMachine4 16702675217
noncomputable def c2754t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0ccbc3e030403033c03fd
noncomputable def c2754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2754t⟩
theorem c2754t_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754t.values = true := by
  decide +kernel
noncomputable def c2754 : VerifiedNonhalting4 := ⟨c2754M,
  GhostNGram.check_neverHalts c2754M c2754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2754t_closed)⟩
noncomputable def c2755M : Machine 4 := unpackMachine4 17989075217
noncomputable def c2755tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3043c13fc00c13304cf00fc00f000c3030c3c33f0
noncomputable def c2755tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fcf0efc38332ff043fd0c3bc03
noncomputable def c2755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2755tl c2755tr
noncomputable def c2755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2755t⟩
theorem c2755tl_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755tl.values = true := by
  decide +kernel
theorem c2755tr_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755tr.values = true := by
  decide +kernel
theorem c2755t_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2755tl c2755tr (by decide +kernel) c2755tl_closed c2755tr_closed
noncomputable def c2755 : VerifiedNonhalting4 := ⟨c2755M,
  GhostNGram.check_neverHalts c2755M c2755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2755t_closed)⟩
noncomputable def c2756M : Machine 4 := unpackMachine4 17992275217
noncomputable def c2756tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cc1f3043fdf3c00c100c303033c30c1
noncomputable def c2756tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc03f0fccff0c38f0e0cc8f32fccbf0e
noncomputable def c2756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2756tl c2756tr
noncomputable def c2756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2756t⟩
theorem c2756tl_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756tl.values = true := by
  decide +kernel
theorem c2756tr_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756tr.values = true := by
  decide +kernel
theorem c2756t_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2756tl c2756tr (by decide +kernel) c2756tl_closed c2756tr_closed
noncomputable def c2756 : VerifiedNonhalting4 := ⟨c2756M,
  GhostNGram.check_neverHalts c2756M c2756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2756t_closed)⟩
noncomputable def c2757M : Machine 4 := unpackMachine4 18008275217
noncomputable def c2757tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9ae8d6b5b600fa006d6d89ae836b5b600fa0dad6d8000edb41a4279a00036d8000000006016b40000180000e000da426ba006d6d8
noncomputable def c2757tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x13c806db5100263b6b2b400036d07cd0000db69f340005a0d99d0000000c80400036d0201000001b66766b58003b21
noncomputable def c2757tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 67165148888) c2757tll c2757tlr
noncomputable def c2757trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9ad6000100c009b5b6d2e0000d6da0f80098db686600000190e080005a04382001e36b6d44135b5adb51001ed6b6d441358076d2e
noncomputable def c2757trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7b5b6a6b001ed6da90c13c8076a6b001e36da9ac0078db6a430026000d6dc009b6d05b704d636da90c135b5b6a43
noncomputable def c2757tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 83080775055) c2757trl c2757trr
noncomputable def c2757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 83095116625) c2757tl c2757tr
noncomputable def c2757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x35b61b6c01d9b6835ad1b5a01b40018000), (unpackWindows 6 3 5 0x13c8013001e09ae6b58000), c2757t⟩
theorem c2757tll_closed : every (GhostNGram.checkLocal c2757M c2757S 2) c2757tll.values = true := by
  decide +kernel
theorem c2757tlr_closed : every (GhostNGram.checkLocal c2757M c2757S 2) c2757tlr.values = true := by
  decide +kernel
theorem c2757tl_closed : every (GhostNGram.checkLocal c2757M c2757S 2) c2757tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 67165148888) c2757tll c2757tlr (by decide +kernel) c2757tll_closed c2757tlr_closed
theorem c2757trl_closed : every (GhostNGram.checkLocal c2757M c2757S 2) c2757trl.values = true := by
  decide +kernel
theorem c2757trr_closed : every (GhostNGram.checkLocal c2757M c2757S 2) c2757trr.values = true := by
  decide +kernel
theorem c2757tr_closed : every (GhostNGram.checkLocal c2757M c2757S 2) c2757tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 83080775055) c2757trl c2757trr (by decide +kernel) c2757trl_closed c2757trr_closed
theorem c2757t_closed : every (GhostNGram.checkLocal c2757M c2757S 2) c2757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 83095116625) c2757tl c2757tr (by decide +kernel) c2757tl_closed c2757tr_closed
noncomputable def c2757 : VerifiedNonhalting4 := ⟨c2757M,
  GhostNGram.check_neverHalts c2757M c2757S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2757t_closed)⟩
noncomputable def c2758M : Machine 4 := unpackMachine4 18011475217
noncomputable def c2758tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x22ba36d36d88ae969b5b622ba0ed36d88ae8d6b5b622ba006d6d88ae836b5b622ba4dad6d8000f6c626e0003b6d89b8000f3b626e00038003690000000006016b40000180000e3b626e22ba00036d8
noncomputable def c2758tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x456d6b6d44115cdadb51045601b6d44000631389d8ad6000ec841158dadb51000001b62762ba5a769e00000000c8062ba35b69e08ae801da7822ba0db69e08ae936da7800005b1389d
noncomputable def c2758tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2386473858776) c2758tll c2758tlr
noncomputable def c2758trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5b187460000db61d180004ed8746002369db0b8008b5b6c2e002336db0b80088ed8c2e045601db0b80005b0e38200018c38e08115ced3b5104563b4ed44115b6d3b5100000190e080088db6c2e
noncomputable def c2758trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x456db6298c115ced8a63045769da98c115b5b6a63045736da98c1158ed8a63045601da98c008ced85cf00236c6173c0088ed85cf0456000163c00880035b70022db6173c1158db6a63
noncomputable def c2758tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2385183245315) c2758trl c2758trr
noncomputable def c2758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74585660241) c2758tl c2758tr
noncomputable def c2758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 5 0x16c6276c36d81db169da6db35b61b6c01da769b6d31da769b66d6b5ad1b5a01b40018000), (unpackWindows 4 3 5 0x2208ae2b58000), c2758t⟩
theorem c2758tll_closed : every (GhostNGram.checkLocal c2758M c2758S 2) c2758tll.values = true := by
  decide +kernel
theorem c2758tlr_closed : every (GhostNGram.checkLocal c2758M c2758S 2) c2758tlr.values = true := by
  decide +kernel
theorem c2758tl_closed : every (GhostNGram.checkLocal c2758M c2758S 2) c2758tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2386473858776) c2758tll c2758tlr (by decide +kernel) c2758tll_closed c2758tlr_closed
theorem c2758trl_closed : every (GhostNGram.checkLocal c2758M c2758S 2) c2758trl.values = true := by
  decide +kernel
theorem c2758trr_closed : every (GhostNGram.checkLocal c2758M c2758S 2) c2758trr.values = true := by
  decide +kernel
theorem c2758tr_closed : every (GhostNGram.checkLocal c2758M c2758S 2) c2758tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2385183245315) c2758trl c2758trr (by decide +kernel) c2758trl_closed c2758trr_closed
theorem c2758t_closed : every (GhostNGram.checkLocal c2758M c2758S 2) c2758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74585660241) c2758tl c2758tr (by decide +kernel) c2758tl_closed c2758tr_closed
noncomputable def c2758 : VerifiedNonhalting4 := ⟨c2758M,
  GhostNGram.check_neverHalts c2758M c2758S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2758t_closed)⟩
noncomputable def c2759M : Machine 4 := unpackMachine4 18021075217
noncomputable def c2759tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd3307cc10ff7cf000c303033c00c1
noncomputable def c2759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fff3e0cc833e3cfbc03
noncomputable def c2759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2759tl c2759tr
noncomputable def c2759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2759t⟩
theorem c2759tl_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759tl.values = true := by
  decide +kernel
theorem c2759tr_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759tr.values = true := by
  decide +kernel
theorem c2759t_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2759tl c2759tr (by decide +kernel) c2759tl_closed c2759tr_closed
noncomputable def c2759 : VerifiedNonhalting4 := ⟨c2759M,
  GhostNGram.check_neverHalts c2759M c2759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2759t_closed)⟩
noncomputable def c2760M : Machine 4 := unpackMachine4 18024275217
noncomputable def c2760t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccfffcf833e3cfbc030ff4cc1f304cf000c30300304332
noncomputable def c2760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2760t⟩
theorem c2760t_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760t.values = true := by
  decide +kernel
noncomputable def c2760 : VerifiedNonhalting4 := ⟨c2760M,
  GhostNGram.check_neverHalts c2760M c2760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2760t_closed)⟩
noncomputable def c2761M : Machine 4 := unpackMachine4 18113875217
noncomputable def c2761tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff40fdc3f43fdf3c00c100c0c3033c30c1
noncomputable def c2761tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccff3ccbf32c0c8332cccbc03
noncomputable def c2761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2761tl c2761tr
noncomputable def c2761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2761t⟩
theorem c2761tl_closed : every (GhostNGram.checkLocal c2761M c2761S 1) c2761tl.values = true := by
  decide +kernel
theorem c2761tr_closed : every (GhostNGram.checkLocal c2761M c2761S 1) c2761tr.values = true := by
  decide +kernel
theorem c2761t_closed : every (GhostNGram.checkLocal c2761M c2761S 1) c2761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2761tl c2761tr (by decide +kernel) c2761tl_closed c2761tr_closed
noncomputable def c2761 : VerifiedNonhalting4 := ⟨c2761M,
  GhostNGram.check_neverHalts c2761M c2761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2761t_closed)⟩
noncomputable def c2762M : Machine 4 := unpackMachine4 18305875277
noncomputable def c2762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff73fdc3040fdc3f4c0cf030cf000c0c30f3c00c1
noncomputable def c2762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc0330ffc3fccc8f32fff70320ccbf32
noncomputable def c2762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2762tl c2762tr
noncomputable def c2762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2762t⟩
theorem c2762tl_closed : every (GhostNGram.checkLocal c2762M c2762S 1) c2762tl.values = true := by
  decide +kernel
theorem c2762tr_closed : every (GhostNGram.checkLocal c2762M c2762S 1) c2762tr.values = true := by
  decide +kernel
theorem c2762t_closed : every (GhostNGram.checkLocal c2762M c2762S 1) c2762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2762tl c2762tr (by decide +kernel) c2762tl_closed c2762tr_closed
noncomputable def c2762 : VerifiedNonhalting4 := ⟨c2762M,
  GhostNGram.check_neverHalts c2762M c2762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2762t_closed)⟩
noncomputable def c2763M : Machine 4 := unpackMachine4 18305875297
noncomputable def c2763tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f7c0c0304cf000c0c30f0c0c0c
noncomputable def c2763tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3ff0ff003f3f43fd0ccbc03
noncomputable def c2763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2763tl c2763tr
noncomputable def c2763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2763t⟩
theorem c2763tl_closed : every (GhostNGram.checkLocal c2763M c2763S 1) c2763tl.values = true := by
  decide +kernel
theorem c2763tr_closed : every (GhostNGram.checkLocal c2763M c2763S 1) c2763tr.values = true := by
  decide +kernel
theorem c2763t_closed : every (GhostNGram.checkLocal c2763M c2763S 1) c2763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2763tl c2763tr (by decide +kernel) c2763tl_closed c2763tr_closed
noncomputable def c2763 : VerifiedNonhalting4 := ⟨c2763M,
  GhostNGram.check_neverHalts c2763M c2763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2763t_closed)⟩
noncomputable def c2764M : Machine 4 := unpackMachine4 18305875337
noncomputable def c2764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f33fc3fd0ccbc033033c0c00c0cf000300c1
noncomputable def c2764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2764t⟩
theorem c2764t_closed : every (GhostNGram.checkLocal c2764M c2764S 1) c2764t.values = true := by
  decide +kernel
noncomputable def c2764 : VerifiedNonhalting4 := ⟨c2764M,
  GhostNGram.check_neverHalts c2764M c2764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2764t_closed)⟩
noncomputable def c2765M : Machine 4 := unpackMachine4 18305875357
noncomputable def c2765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f4001030403d0030c0c00c0c3033c3c0c
noncomputable def c2765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff00cc3ff0fc33203f43fd00c8c03
noncomputable def c2765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2765tl c2765tr
noncomputable def c2765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2765t⟩
theorem c2765tl_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765tl.values = true := by
  decide +kernel
theorem c2765tr_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765tr.values = true := by
  decide +kernel
theorem c2765t_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2765tl c2765tr (by decide +kernel) c2765tl_closed c2765tr_closed
noncomputable def c2765 : VerifiedNonhalting4 := ⟨c2765M,
  GhostNGram.check_neverHalts c2765M c2765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2765t_closed)⟩
noncomputable def c2766M : Machine 4 := unpackMachine4 18305875397
noncomputable def c2766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff30ffc3ff00c003300c03f0ff7c0c030400c00c0cf03030332
noncomputable def c2766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2766t⟩
theorem c2766t_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766t.values = true := by
  decide +kernel
noncomputable def c2766 : VerifiedNonhalting4 := ⟨c2766M,
  GhostNGram.check_neverHalts c2766M c2766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2766t_closed)⟩
noncomputable def c2767M : Machine 4 := unpackMachine4 18305875477
noncomputable def c2767t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccff0cc83fdf0cbc0333f7c3c0304cf000c3c3030f3cfd
noncomputable def c2767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2767t⟩
theorem c2767t_closed : every (GhostNGram.checkLocal c2767M c2767S 1) c2767t.values = true := by
  decide +kernel
noncomputable def c2767 : VerifiedNonhalting4 := ⟨c2767M,
  GhostNGram.check_neverHalts c2767M c2767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2767t_closed)⟩
noncomputable def c2768M : Machine 4 := unpackMachine4 18305875537
noncomputable def c2768tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc3ff00fc33f3cfc3fc0c3c00c0cf00fc3c3c
noncomputable def c2768tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff0ccbc0303043c10ff7c3f
noncomputable def c2768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2768tl c2768tr
noncomputable def c2768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2768t⟩
theorem c2768tl_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768tl.values = true := by
  decide +kernel
theorem c2768tr_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768tr.values = true := by
  decide +kernel
theorem c2768t_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2768tl c2768tr (by decide +kernel) c2768tl_closed c2768tr_closed
noncomputable def c2768 : VerifiedNonhalting4 := ⟨c2768M,
  GhostNGram.check_neverHalts c2768M c2768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2768t_closed)⟩
noncomputable def c2769M : Machine 4 := unpackMachine4 18305875557
noncomputable def c2769t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccfff00c3fd0cc8c3f33f40c103f4c3c00c0cf0f0f3cfd
noncomputable def c2769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2769t⟩
theorem c2769t_closed : every (GhostNGram.checkLocal c2769M c2769S 1) c2769t.values = true := by
  decide +kernel
noncomputable def c2769 : VerifiedNonhalting4 := ⟨c2769M,
  GhostNGram.check_neverHalts c2769M c2769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2769t_closed)⟩
noncomputable def c2770M : Machine 4 := unpackMachine4 18305875597
noncomputable def c2770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3ff00cc3f03fc0c10ff4c3c00c0cf0f0f0332
noncomputable def c2770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2770t⟩
theorem c2770t_closed : every (GhostNGram.checkLocal c2770M c2770S 1) c2770t.values = true := by
  decide +kernel
noncomputable def c2770 : VerifiedNonhalting4 := ⟨c2770M,
  GhostNGram.check_neverHalts c2770M c2770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2770t_closed)⟩
noncomputable def c2771M : Machine 4 := unpackMachine4 18443475217
noncomputable def c2771tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffdc3f43fdcff40c1c304cf000c0c30f3c00fd
noncomputable def c2771tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc0330ffc3ffcc8c0e0ccb3323ccbc0e
noncomputable def c2771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2771tl c2771tr
noncomputable def c2771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2771t⟩
theorem c2771tl_closed : every (GhostNGram.checkLocal c2771M c2771S 1) c2771tl.values = true := by
  decide +kernel
theorem c2771tr_closed : every (GhostNGram.checkLocal c2771M c2771S 1) c2771tr.values = true := by
  decide +kernel
theorem c2771t_closed : every (GhostNGram.checkLocal c2771M c2771S 1) c2771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2771tl c2771tr (by decide +kernel) c2771tl_closed c2771tr_closed
noncomputable def c2771 : VerifiedNonhalting4 := ⟨c2771M,
  GhostNGram.check_neverHalts c2771M c2771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2771t_closed)⟩
noncomputable def c2772M : Machine 4 := unpackMachine4 18475475217
noncomputable def c2772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccfff0f833230fbc030ff4cfdf3f4cf000c3c300307c32
noncomputable def c2772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2772t⟩
theorem c2772t_closed : every (GhostNGram.checkLocal c2772M c2772S 1) c2772t.values = true := by
  decide +kernel
noncomputable def c2772 : VerifiedNonhalting4 := ⟨c2772M,
  GhostNGram.check_neverHalts c2772M c2772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2772t_closed)⟩
noncomputable def c2773M : Machine 4 := unpackMachine4 18625875217
noncomputable def c2773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f33fc3fd0ccbc330304cfd00c3c3033c3cfd
noncomputable def c2773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2773t⟩
theorem c2773t_closed : every (GhostNGram.checkLocal c2773M c2773S 1) c2773t.values = true := by
  decide +kernel
noncomputable def c2773 : VerifiedNonhalting4 := ⟨c2773M,
  GhostNGram.check_neverHalts c2773M c2773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2773t_closed)⟩
noncomputable def c2774M : Machine 4 := unpackMachine4 18699475217
noncomputable def c2774tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff4ffd03f70fd0ff7c010304cf000c0c30f3c30c1
noncomputable def c2774tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0ccc3ff0fff32303b332c0c83323ccbc0e
noncomputable def c2774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2774tl c2774tr
noncomputable def c2774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2774t⟩
theorem c2774tl_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774tl.values = true := by
  decide +kernel
theorem c2774tr_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774tr.values = true := by
  decide +kernel
theorem c2774t_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2774tl c2774tr (by decide +kernel) c2774tl_closed c2774tr_closed
noncomputable def c2774 : VerifiedNonhalting4 := ⟨c2774M,
  GhostNGram.check_neverHalts c2774M c2774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2774t_closed)⟩
noncomputable def c2775M : Machine 4 := unpackMachine4 18731475217
noncomputable def c2775t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfff0cfc3f30fbc320ccbc3ef3f40c133f4cf000c3c30f0043fd
noncomputable def c2775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2775t⟩
theorem c2775t_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775t.values = true := by
  decide +kernel
noncomputable def c2775 : VerifiedNonhalting4 := ⟨c2775M,
  GhostNGram.check_neverHalts c2775M c2775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2775t_closed)⟩
noncomputable def c2776M : Machine 4 := unpackMachine4 18753875217
noncomputable def c2776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fccfff0c8332f0cccfdf3f4cf000c3c3003043fd
noncomputable def c2776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2776t⟩
theorem c2776t_closed : every (GhostNGram.checkLocal c2776M c2776S 1) c2776t.values = true := by
  decide +kernel
noncomputable def c2776 : VerifiedNonhalting4 := ⟨c2776M,
  GhostNGram.check_neverHalts c2776M c2776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2776t_closed)⟩
noncomputable def c2777M : Machine 4 := unpackMachine4 18945875237
noncomputable def c2777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff40c1c3043fdc030ccc00c0cf0f3c3ccc
noncomputable def c2777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cfc3f33fcf32fff4332cccbf32
noncomputable def c2777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2777tl c2777tr
noncomputable def c2777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2777t⟩
theorem c2777tl_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777tl.values = true := by
  decide +kernel
theorem c2777tr_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777tr.values = true := by
  decide +kernel
theorem c2777t_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2777tl c2777tr (by decide +kernel) c2777tl_closed c2777tr_closed
noncomputable def c2777 : VerifiedNonhalting4 := ⟨c2777M,
  GhostNGram.check_neverHalts c2777M c2777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2777t_closed)⟩
noncomputable def c2778M : Machine 4 := unpackMachine4 18945875337
noncomputable def c2778tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfccff30ccc3c33f0cf330c0cf030ff000c0cf0003030c
noncomputable def c2778tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3ffcf3ffcfc330ff4332fccfc3f
noncomputable def c2778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2778tl c2778tr
noncomputable def c2778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2778t⟩
theorem c2778tl_closed : every (GhostNGram.checkLocal c2778M c2778S 1) c2778tl.values = true := by
  decide +kernel
theorem c2778tr_closed : every (GhostNGram.checkLocal c2778M c2778S 1) c2778tr.values = true := by
  decide +kernel
theorem c2778t_closed : every (GhostNGram.checkLocal c2778M c2778S 1) c2778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2778tl c2778tr (by decide +kernel) c2778tl_closed c2778tr_closed
noncomputable def c2778 : VerifiedNonhalting4 := ⟨c2778M,
  GhostNGram.check_neverHalts c2778M c2778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2778t_closed)⟩
noncomputable def c2779M : Machine 4 := unpackMachine4 18945875357
noncomputable def c2779tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f4f3dfcf40c1ff303010cf43cc3333ccc33c003030c0f303fc0fcc
noncomputable def c2779tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3ff0fcf3f33ffff3f3ccff3fccc0320ccbc3333ccc3f
noncomputable def c2779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2779tl c2779tr
noncomputable def c2779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2779t⟩
theorem c2779tl_closed : every (GhostNGram.checkLocal c2779M c2779S 1) c2779tl.values = true := by
  decide +kernel
theorem c2779tr_closed : every (GhostNGram.checkLocal c2779M c2779S 1) c2779tr.values = true := by
  decide +kernel
theorem c2779t_closed : every (GhostNGram.checkLocal c2779M c2779S 1) c2779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2779tl c2779tr (by decide +kernel) c2779tl_closed c2779tr_closed
noncomputable def c2779 : VerifiedNonhalting4 := ⟨c2779M,
  GhostNGram.check_neverHalts c2779M c2779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2779t_closed)⟩
noncomputable def c2780M : Machine 4 := unpackMachine4 18945875397
noncomputable def c2780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccbc330f07fcc03043fd0f30cccf330cf000c00f03fc0fcc
noncomputable def c2780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff3cfff3ff3ffff3f0ffcf3fccccf33fcc33f
noncomputable def c2780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c2780tl c2780tr
noncomputable def c2780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2780t⟩
theorem c2780tl_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780tl.values = true := by
  decide +kernel
theorem c2780tr_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780tr.values = true := by
  decide +kernel
theorem c2780t_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c2780tl c2780tr (by decide +kernel) c2780tl_closed c2780tr_closed
noncomputable def c2780 : VerifiedNonhalting4 := ⟨c2780M,
  GhostNGram.check_neverHalts c2780M c2780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2780t_closed)⟩
noncomputable def c2781M : Machine 4 := unpackMachine4 18945875537
noncomputable def c2781tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff0ff000c0cf00fc0cfc
noncomputable def c2781tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc330f043fd0ccbc3f
noncomputable def c2781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2781tl c2781tr
noncomputable def c2781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2781t⟩
theorem c2781tl_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781tl.values = true := by
  decide +kernel
theorem c2781tr_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781tr.values = true := by
  decide +kernel
theorem c2781t_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2781tl c2781tr (by decide +kernel) c2781tl_closed c2781tr_closed
noncomputable def c2781 : VerifiedNonhalting4 := ⟨c2781M,
  GhostNGram.check_neverHalts c2781M c2781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2781t_closed)⟩
noncomputable def c2782M : Machine 4 := unpackMachine4 18945875557
noncomputable def c2782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc33fff4332f0fc0c10ff4cfc00c0cf0f3f0ffd
noncomputable def c2782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2782t⟩
theorem c2782t_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782t.values = true := by
  decide +kernel
noncomputable def c2782 : VerifiedNonhalting4 := ⟨c2782M,
  GhostNGram.check_neverHalts c2782M c2782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2782t_closed)⟩
noncomputable def c2783M : Machine 4 := unpackMachine4 18945875597
noncomputable def c2783t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff0cc80c10ff4cfc00c0cf0f3f3c33
noncomputable def c2783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2783t⟩
theorem c2783t_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783t.values = true := by
  decide +kernel
noncomputable def c2783 : VerifiedNonhalting4 := ⟨c2783M,
  GhostNGram.check_neverHalts c2783M c2783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2783t_closed)⟩
noncomputable def c2784M : Machine 4 := unpackMachine4 19083475217
noncomputable def c2784tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffdc3f43fdcff40c1c304cf000c0c30f3c00fd
noncomputable def c2784tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0ccc3ff0ff00e3338f320ccb332fccbcce
noncomputable def c2784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2784tl c2784tr
noncomputable def c2784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2784t⟩
theorem c2784tl_closed : every (GhostNGram.checkLocal c2784M c2784S 1) c2784tl.values = true := by
  decide +kernel
theorem c2784tr_closed : every (GhostNGram.checkLocal c2784M c2784S 1) c2784tr.values = true := by
  decide +kernel
theorem c2784t_closed : every (GhostNGram.checkLocal c2784M c2784S 1) c2784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2784tl c2784tr (by decide +kernel) c2784tl_closed c2784tr_closed
noncomputable def c2784 : VerifiedNonhalting4 := ⟨c2784M,
  GhostNGram.check_neverHalts c2784M c2784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2784t_closed)⟩
noncomputable def c2785M : Machine 4 := unpackMachine4 19115475217
noncomputable def c2785t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfff0cfc3f33f8332f0fbcfe0ff4cfdf3f4cf000c3c300307c32
noncomputable def c2785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2785t⟩
theorem c2785t_closed : every (GhostNGram.checkLocal c2785M c2785S 1) c2785t.values = true := by
  decide +kernel
noncomputable def c2785 : VerifiedNonhalting4 := ⟨c2785M,
  GhostNGram.check_neverHalts c2785M c2785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2785t_closed)⟩
noncomputable def c2786M : Machine 4 := unpackMachine4 19134675217
noncomputable def c2786t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3fff3f833233f80c100c0cf00ff7c33
noncomputable def c2786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2786t⟩
theorem c2786t_closed : every (GhostNGram.checkLocal c2786M c2786S 1) c2786t.values = true := by
  decide +kernel
noncomputable def c2786 : VerifiedNonhalting4 := ⟨c2786M,
  GhostNGram.check_neverHalts c2786M c2786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2786t_closed)⟩
noncomputable def c2787M : Machine 4 := unpackMachine4 20673875257
noncomputable def c2787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30403dcf30fcc03040ccc330cf000c0c30f3c03cc
noncomputable def c2787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff3cc8c0330ff0320ccb3fdc3f43fd3ff7332
noncomputable def c2787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2787tl c2787tr
noncomputable def c2787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2787t⟩
theorem c2787tl_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787tl.values = true := by
  decide +kernel
theorem c2787tr_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787tr.values = true := by
  decide +kernel
theorem c2787t_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2787tl c2787tr (by decide +kernel) c2787tl_closed c2787tr_closed
noncomputable def c2787 : VerifiedNonhalting4 := ⟨c2787M,
  GhostNGram.check_neverHalts c2787M c2787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2787t_closed)⟩
noncomputable def c2788M : Machine 4 := unpackMachine4 20737875257
noncomputable def c2788tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf40fd3f300c1c3070cc0f33cf000c0cf003333cc
noncomputable def c2788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcffc00cc0330ff3323cc8ffd0ff73fd0cc8003
noncomputable def c2788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2788tl c2788tr
noncomputable def c2788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2788t⟩
theorem c2788tl_closed : every (GhostNGram.checkLocal c2788M c2788S 1) c2788tl.values = true := by
  decide +kernel
theorem c2788tr_closed : every (GhostNGram.checkLocal c2788M c2788S 1) c2788tr.values = true := by
  decide +kernel
theorem c2788t_closed : every (GhostNGram.checkLocal c2788M c2788S 1) c2788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2788tl c2788tr (by decide +kernel) c2788tl_closed c2788tr_closed
noncomputable def c2788 : VerifiedNonhalting4 := ⟨c2788M,
  GhostNGram.check_neverHalts c2788M c2788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2788t_closed)⟩
noncomputable def c2789M : Machine 4 := unpackMachine4 21313875257
noncomputable def c2789tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3330cc3333cf000c3c3033c00cc
noncomputable def c2789tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f403dc0f40c1cf30fccff330c1
noncomputable def c2789tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c2789tll c2789tlr
noncomputable def c2789tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33fcc333ccbf3230fc332fff7c32cff4cfdf3f43fd3ff7332
noncomputable def c2789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2789tl c2789tr
noncomputable def c2789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2789t⟩
theorem c2789tll_closed : every (GhostNGram.checkLocal c2789M c2789S 1) c2789tll.values = true := by
  decide +kernel
theorem c2789tlr_closed : every (GhostNGram.checkLocal c2789M c2789S 1) c2789tlr.values = true := by
  decide +kernel
theorem c2789tl_closed : every (GhostNGram.checkLocal c2789M c2789S 1) c2789tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c2789tll c2789tlr (by decide +kernel) c2789tll_closed c2789tlr_closed
theorem c2789tr_closed : every (GhostNGram.checkLocal c2789M c2789S 1) c2789tr.values = true := by
  decide +kernel
theorem c2789t_closed : every (GhostNGram.checkLocal c2789M c2789S 1) c2789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2789tl c2789tr (by decide +kernel) c2789tl_closed c2789tr_closed
noncomputable def c2789 : VerifiedNonhalting4 := ⟨c2789M,
  GhostNGram.check_neverHalts c2789M c2789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2789t_closed)⟩
noncomputable def c2790M : Machine 4 := unpackMachine4 20494675277
noncomputable def c2790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf043cc03043f000c00f033c0ff0
noncomputable def c2790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc03f0cc80ce0f380ff
noncomputable def c2790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2790tl c2790tr
noncomputable def c2790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2790t⟩
theorem c2790tl_closed : every (GhostNGram.checkLocal c2790M c2790S 1) c2790tl.values = true := by
  decide +kernel
theorem c2790tr_closed : every (GhostNGram.checkLocal c2790M c2790S 1) c2790tr.values = true := by
  decide +kernel
theorem c2790t_closed : every (GhostNGram.checkLocal c2790M c2790S 1) c2790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2790tl c2790tr (by decide +kernel) c2790tl_closed c2790tr_closed
noncomputable def c2790 : VerifiedNonhalting4 := ⟨c2790M,
  GhostNGram.check_neverHalts c2790M c2790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2790t_closed)⟩
noncomputable def c2791M : Machine 4 := unpackMachine4 21313875397
noncomputable def c2791tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc0333ccc0f33c0c00c0cf03fc3f0c
noncomputable def c2791tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fcff20ff433233c8333
noncomputable def c2791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2791tl c2791tr
noncomputable def c2791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2791t⟩
theorem c2791tl_closed : every (GhostNGram.checkLocal c2791M c2791S 1) c2791tl.values = true := by
  decide +kernel
theorem c2791tr_closed : every (GhostNGram.checkLocal c2791M c2791S 1) c2791tr.values = true := by
  decide +kernel
theorem c2791t_closed : every (GhostNGram.checkLocal c2791M c2791S 1) c2791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2791tl c2791tr (by decide +kernel) c2791tl_closed c2791tr_closed
noncomputable def c2791 : VerifiedNonhalting4 := ⟨c2791M,
  GhostNGram.check_neverHalts c2791M c2791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2791t_closed)⟩
noncomputable def c2792M : Machine 4 := unpackMachine4 21377875397
noncomputable def c2792tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4fcc03043c13fc0ccc00c00f033c03cc
noncomputable def c2792tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0fc33f0ccccf33fcff3f
noncomputable def c2792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2792tl c2792tr
noncomputable def c2792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2792t⟩
theorem c2792tl_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792tl.values = true := by
  decide +kernel
theorem c2792tr_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792tr.values = true := by
  decide +kernel
theorem c2792t_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2792tl c2792tr (by decide +kernel) c2792tl_closed c2792tr_closed
noncomputable def c2792 : VerifiedNonhalting4 := ⟨c2792M,
  GhostNGram.check_neverHalts c2792M c2792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2792t_closed)⟩
noncomputable def c2793M : Machine 4 := unpackMachine4 20673875457
noncomputable def c2793tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f30fc33f3cf000c0c3033c00fc
noncomputable def c2793tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4c3df0f40c1cff0ffcfff30c1
noncomputable def c2793tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2793tll c2793tlr
noncomputable def c2793tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffc033ccbf3230fc332fff7032cff4cfdf3f43fd3ff7332
noncomputable def c2793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2793tl c2793tr
noncomputable def c2793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2793t⟩
theorem c2793tll_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793tll.values = true := by
  decide +kernel
theorem c2793tlr_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793tlr.values = true := by
  decide +kernel
theorem c2793tl_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2793tll c2793tlr (by decide +kernel) c2793tll_closed c2793tlr_closed
theorem c2793tr_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793tr.values = true := by
  decide +kernel
theorem c2793t_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2793tl c2793tr (by decide +kernel) c2793tl_closed c2793tr_closed
noncomputable def c2793 : VerifiedNonhalting4 := ⟨c2793M,
  GhostNGram.check_neverHalts c2793M c2793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2793t_closed)⟩
noncomputable def c2794M : Machine 4 := unpackMachine4 20737875457
noncomputable def c2794tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfdc307ffc0307c3dcff3cfc0ff3cf000c0cf033f0ffc
noncomputable def c2794tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc03000f003f0ff3323ccbffdcff4ffd0ccbf32
noncomputable def c2794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2794tl c2794tr
noncomputable def c2794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2794t⟩
theorem c2794tl_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794tl.values = true := by
  decide +kernel
theorem c2794tr_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794tr.values = true := by
  decide +kernel
theorem c2794t_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2794tl c2794tr (by decide +kernel) c2794tl_closed c2794tr_closed
noncomputable def c2794 : VerifiedNonhalting4 := ⟨c2794M,
  GhostNGram.check_neverHalts c2794M c2794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2794t_closed)⟩
noncomputable def c2795M : Machine 4 := unpackMachine4 21057875457
noncomputable def c2795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fcc3ff0fc33233f43fdf00cc3d0ff00c133f003033c00fcf3f3c3d
noncomputable def c2795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2795t⟩
theorem c2795t_closed : every (GhostNGram.checkLocal c2795M c2795S 1) c2795t.values = true := by
  decide +kernel
noncomputable def c2795 : VerifiedNonhalting4 := ⟨c2795M,
  GhostNGram.check_neverHalts c2795M c2795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2795t_closed)⟩
noncomputable def c2796M : Machine 4 := unpackMachine4 21185875457
noncomputable def c2796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfff0cfc3f0ff4cfdf3f43320307cfc0ff0cf000c3c3033f3c3d
noncomputable def c2796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2796t⟩
theorem c2796t_closed : every (GhostNGram.checkLocal c2796M c2796S 1) c2796t.values = true := by
  decide +kernel
noncomputable def c2796 : VerifiedNonhalting4 := ⟨c2796M,
  GhostNGram.check_neverHalts c2796M c2796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2796t_closed)⟩
noncomputable def c2797M : Machine 4 := unpackMachine4 21313875457
noncomputable def c2797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ffc33f0ffc32f3f43fd0ccbc3d0ff00c133f0030f0c0cf0f3f0cfd
noncomputable def c2797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2797t⟩
theorem c2797t_closed : every (GhostNGram.checkLocal c2797M c2797S 1) c2797t.values = true := by
  decide +kernel
noncomputable def c2797 : VerifiedNonhalting4 := ⟨c2797M,
  GhostNGram.check_neverHalts c2797M c2797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2797t_closed)⟩
noncomputable def c2798M : Machine 4 := unpackMachine4 21697875457
noncomputable def c2798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304ffcfff3cfc00c0cf033f03fc
noncomputable def c2798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fc33233f7cfd0ff7c33
noncomputable def c2798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2798tl c2798tr
noncomputable def c2798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2798t⟩
theorem c2798tl_closed : every (GhostNGram.checkLocal c2798M c2798S 1) c2798tl.values = true := by
  decide +kernel
theorem c2798tr_closed : every (GhostNGram.checkLocal c2798M c2798S 1) c2798tr.values = true := by
  decide +kernel
theorem c2798t_closed : every (GhostNGram.checkLocal c2798M c2798S 1) c2798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2798tl c2798tr (by decide +kernel) c2798tl_closed c2798tr_closed
noncomputable def c2798 : VerifiedNonhalting4 := ⟨c2798M,
  GhostNGram.check_neverHalts c2798M c2798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2798t_closed)⟩
noncomputable def c2799M : Machine 4 := unpackMachine4 20494675477
noncomputable def c2799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0cc8ccec0fc0c100c0cf00ff03fd
noncomputable def c2799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2799t⟩
theorem c2799t_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799t.values = true := by
  decide +kernel
noncomputable def c2799 : VerifiedNonhalting4 := ⟨c2799M,
  GhostNGram.check_neverHalts c2799M c2799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2799t_closed)⟩
noncomputable def c2800M : Machine 4 := unpackMachine4 20488275577
noncomputable def c2800t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fc3f20ff43320f380c10ff0ffc03f003033c0ff033f00fd
noncomputable def c2800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2800t⟩
theorem c2800t_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800t.values = true := by
  decide +kernel
noncomputable def c2800 : VerifiedNonhalting4 := ⟨c2800M,
  GhostNGram.check_neverHalts c2800M c2800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2800t_closed)⟩
noncomputable def c2801M : Machine 4 := unpackMachine4 20520275577
noncomputable def c2801tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd3ff00c133f4cfc00c0cf03fc03fc
noncomputable def c2801tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0cc83f20ff8cff
noncomputable def c2801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2801tl c2801tr
noncomputable def c2801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2801t⟩
theorem c2801tl_closed : every (GhostNGram.checkLocal c2801M c2801S 1) c2801tl.values = true := by
  decide +kernel
theorem c2801tr_closed : every (GhostNGram.checkLocal c2801M c2801S 1) c2801tr.values = true := by
  decide +kernel
theorem c2801t_closed : every (GhostNGram.checkLocal c2801M c2801S 1) c2801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2801tl c2801tr (by decide +kernel) c2801tl_closed c2801tr_closed
noncomputable def c2801 : VerifiedNonhalting4 := ⟨c2801M,
  GhostNGram.check_neverHalts c2801M c2801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2801t_closed)⟩
noncomputable def c2802M : Machine 4 := unpackMachine4 20609875597
noncomputable def c2802t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3c30ff433230fc3fc0304ff000c0cf003f00fd
noncomputable def c2802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2802t⟩
theorem c2802t_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802t.values = true := by
  decide +kernel
noncomputable def c2802 : VerifiedNonhalting4 := ⟨c2802M,
  GhostNGram.check_neverHalts c2802M c2802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2802t_closed)⟩
noncomputable def c2803M : Machine 4 := unpackMachine4 21249875597
noncomputable def c2803tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4ffc03043c13fc0cfc00c0cf00fc03fc
noncomputable def c2803tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f3ff43320fcccff
noncomputable def c2803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2803tl c2803tr
noncomputable def c2803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2803t⟩
theorem c2803tl_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803tl.values = true := by
  decide +kernel
theorem c2803tr_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803tr.values = true := by
  decide +kernel
theorem c2803t_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2803tl c2803tr (by decide +kernel) c2803tl_closed c2803tr_closed
noncomputable def c2803 : VerifiedNonhalting4 := ⟨c2803M,
  GhostNGram.check_neverHalts c2803M c2803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2803t_closed)⟩
noncomputable def c2804M : Machine 4 := unpackMachine4 23112275217
noncomputable def c2804t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff300cc3f03383320c383ce03f4cc100f4cf000c303003043fd
noncomputable def c2804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2804t⟩
theorem c2804t_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804t.values = true := by
  decide +kernel
noncomputable def c2804 : VerifiedNonhalting4 := ⟨c2804M,
  GhostNGram.check_neverHalts c2804M c2804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2804t_closed)⟩
noncomputable def c2805M : Machine 4 := unpackMachine4 23240275217
noncomputable def c2805tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff4ffd03f70fd0ff40c1c304cf000c0c30f3c003d
noncomputable def c2805tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff3f38c0330ff0ce0f38f320ccb332033b3ce
noncomputable def c2805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2805tl c2805tr
noncomputable def c2805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2805t⟩
theorem c2805tl_closed : every (GhostNGram.checkLocal c2805M c2805S 1) c2805tl.values = true := by
  decide +kernel
theorem c2805tr_closed : every (GhostNGram.checkLocal c2805M c2805S 1) c2805tr.values = true := by
  decide +kernel
theorem c2805t_closed : every (GhostNGram.checkLocal c2805M c2805S 1) c2805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2805tl c2805tr (by decide +kernel) c2805tl_closed c2805tr_closed
noncomputable def c2805 : VerifiedNonhalting4 := ⟨c2805M,
  GhostNGram.check_neverHalts c2805M c2805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2805t_closed)⟩
noncomputable def c2806M : Machine 4 := unpackMachine4 23304275217
noncomputable def c2806tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff4332c3f43fdcff70c100f7cf000c0cf003040fd
noncomputable def c2806tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcffc00cc0330ff3ce3f3b0ce3cc80ce0f38003
noncomputable def c2806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2806tl c2806tr
noncomputable def c2806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2806t⟩
theorem c2806tl_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806tl.values = true := by
  decide +kernel
theorem c2806tr_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806tr.values = true := by
  decide +kernel
theorem c2806t_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2806tl c2806tr (by decide +kernel) c2806tl_closed c2806tr_closed
noncomputable def c2806 : VerifiedNonhalting4 := ⟨c2806M,
  GhostNGram.check_neverHalts c2806M c2806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2806t_closed)⟩
noncomputable def c2807M : Machine 4 := unpackMachine4 23752275217
noncomputable def c2807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff4ffd33f40fdc3f43fd00f40c1c304cf000c3c30f3c303d
noncomputable def c2807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc3f3f38c33f0fccce0f380ceccc8f32c33b3ce
noncomputable def c2807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2807tl c2807tr
noncomputable def c2807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2807t⟩
theorem c2807tl_closed : every (GhostNGram.checkLocal c2807M c2807S 1) c2807tl.values = true := by
  decide +kernel
theorem c2807tr_closed : every (GhostNGram.checkLocal c2807M c2807S 1) c2807tr.values = true := by
  decide +kernel
theorem c2807t_closed : every (GhostNGram.checkLocal c2807M c2807S 1) c2807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2807tl c2807tr (by decide +kernel) c2807tl_closed c2807tr_closed
noncomputable def c2807 : VerifiedNonhalting4 := ⟨c2807M,
  GhostNGram.check_neverHalts c2807M c2807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2807t_closed)⟩
noncomputable def c2808M : Machine 4 := unpackMachine4 23880275217
noncomputable def c2808tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f70c100f7cf000c3c3033c00c1
noncomputable def c2808tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8ffdfff43fdc3f4cfdf3f73fd
noncomputable def c2808tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2808tll c2808tlr
noncomputable def c2808tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33fcc333f3bfce30fc3ce333bcce033b3323ccbf32c33b3ce
noncomputable def c2808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2808tl c2808tr
noncomputable def c2808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2808t⟩
theorem c2808tll_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808tll.values = true := by
  decide +kernel
theorem c2808tlr_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808tlr.values = true := by
  decide +kernel
theorem c2808tl_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2808tll c2808tlr (by decide +kernel) c2808tll_closed c2808tlr_closed
theorem c2808tr_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808tr.values = true := by
  decide +kernel
theorem c2808t_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2808tl c2808tr (by decide +kernel) c2808tl_closed c2808tr_closed
noncomputable def c2808 : VerifiedNonhalting4 := ⟨c2808M,
  GhostNGram.check_neverHalts c2808M c2808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2808t_closed)⟩
noncomputable def c2809M : Machine 4 := unpackMachine4 23051475217
noncomputable def c2809t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f33fc0ce0cc800e0f380fd0ff4cf000c0c300304032
noncomputable def c2809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2809t⟩
theorem c2809t_closed : every (GhostNGram.checkLocal c2809M c2809S 1) c2809t.values = true := by
  decide +kernel
noncomputable def c2809 : VerifiedNonhalting4 := ⟨c2809M,
  GhostNGram.check_neverHalts c2809M c2809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2809t_closed)⟩
noncomputable def c2810M : Machine 4 := unpackMachine4 23054675237
noncomputable def c2810tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccb3323ff43fdcff7ffd0304cccf333cf000c0cf0c0330c1
noncomputable def c2810tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fc0ff3f3bfcec3ffff20f3b3f2fcc83f23fcb3ce
noncomputable def c2810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2810tl c2810tr
noncomputable def c2810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2810t⟩
theorem c2810tl_closed : every (GhostNGram.checkLocal c2810M c2810S 1) c2810tl.values = true := by
  decide +kernel
theorem c2810tr_closed : every (GhostNGram.checkLocal c2810M c2810S 1) c2810tr.values = true := by
  decide +kernel
theorem c2810t_closed : every (GhostNGram.checkLocal c2810M c2810S 1) c2810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2810tl c2810tr (by decide +kernel) c2810tl_closed c2810tr_closed
noncomputable def c2810 : VerifiedNonhalting4 := ⟨c2810M,
  GhostNGram.check_neverHalts c2810M c2810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2810t_closed)⟩
noncomputable def c2811M : Machine 4 := unpackMachine4 23144275217
noncomputable def c2811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf307c3d33f40c100c303033c0cc1
noncomputable def c2811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0ffbc03f0fccfe0cf8f3efcfbcfe
noncomputable def c2811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2811tl c2811tr
noncomputable def c2811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2811t⟩
theorem c2811tl_closed : every (GhostNGram.checkLocal c2811M c2811S 1) c2811tl.values = true := by
  decide +kernel
theorem c2811tr_closed : every (GhostNGram.checkLocal c2811M c2811S 1) c2811tr.values = true := by
  decide +kernel
theorem c2811t_closed : every (GhostNGram.checkLocal c2811M c2811S 1) c2811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2811tl c2811tr (by decide +kernel) c2811tl_closed c2811tr_closed
noncomputable def c2811 : VerifiedNonhalting4 := ⟨c2811M,
  GhostNGram.check_neverHalts c2811M c2811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2811t_closed)⟩
noncomputable def c2812M : Machine 4 := unpackMachine4 23272275217
noncomputable def c2812tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f70c130f7cf000c0c3033c00c1
noncomputable def c2812tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8ffdfff43fdc3f4cfdf3f73fd
noncomputable def c2812tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2812tll c2812tlr
noncomputable def c2812tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffc033ffbffe30fc3fe33fbcfe03fb3323ccbf32c3fb3fe
noncomputable def c2812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2812tl c2812tr
noncomputable def c2812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2812t⟩
theorem c2812tll_closed : every (GhostNGram.checkLocal c2812M c2812S 1) c2812tll.values = true := by
  decide +kernel
theorem c2812tlr_closed : every (GhostNGram.checkLocal c2812M c2812S 1) c2812tlr.values = true := by
  decide +kernel
theorem c2812tl_closed : every (GhostNGram.checkLocal c2812M c2812S 1) c2812tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2812tll c2812tlr (by decide +kernel) c2812tll_closed c2812tlr_closed
theorem c2812tr_closed : every (GhostNGram.checkLocal c2812M c2812S 1) c2812tr.values = true := by
  decide +kernel
theorem c2812t_closed : every (GhostNGram.checkLocal c2812M c2812S 1) c2812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2812tl c2812tr (by decide +kernel) c2812tl_closed c2812tr_closed
noncomputable def c2812 : VerifiedNonhalting4 := ⟨c2812M,
  GhostNGram.check_neverHalts c2812M c2812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2812t_closed)⟩
noncomputable def c2813M : Machine 4 := unpackMachine4 23336275217
noncomputable def c2813tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccb3323ff43fdcff7ffd33f70c1f0f7cf000c0cf00307cfd
noncomputable def c2813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc03000f003f0ff3fe3ffbcfefcc8cfe0ffbffe
noncomputable def c2813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2813tl c2813tr
noncomputable def c2813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2813t⟩
theorem c2813tl_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813tl.values = true := by
  decide +kernel
theorem c2813tr_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813tr.values = true := by
  decide +kernel
theorem c2813t_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2813tl c2813tr (by decide +kernel) c2813tl_closed c2813tr_closed
noncomputable def c2813 : VerifiedNonhalting4 := ⟨c2813M,
  GhostNGram.check_neverHalts c2813M c2813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2813t_closed)⟩
noncomputable def c2814M : Machine 4 := unpackMachine4 23656275217
noncomputable def c2814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fcc3ff0fc3fe33fbcfef00c33233f43fd30f403033c00c1f0f40fe
noncomputable def c2814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2814t⟩
theorem c2814t_closed : every (GhostNGram.checkLocal c2814M c2814S 1) c2814t.values = true := by
  decide +kernel
noncomputable def c2814 : VerifiedNonhalting4 := ⟨c2814M,
  GhostNGram.check_neverHalts c2814M c2814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2814t_closed)⟩
noncomputable def c2815M : Machine 4 := unpackMachine4 23784275217
noncomputable def c2815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfff0cfc3ff3f833233f83fef3f7c3d33f4cf000c3c3003043fd
noncomputable def c2815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2815t⟩
theorem c2815t_closed : every (GhostNGram.checkLocal c2815M c2815S 1) c2815t.values = true := by
  decide +kernel
noncomputable def c2815 : VerifiedNonhalting4 := ⟨c2815M,
  GhostNGram.check_neverHalts c2815M c2815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2815t_closed)⟩
noncomputable def c2816M : Machine 4 := unpackMachine4 23912275217
noncomputable def c2816t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ffc33f0ffcfe0cc8cfe0ff83fd33f7cfd0304030f0c0cf0f0f7c32
noncomputable def c2816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2816t⟩
theorem c2816t_closed : every (GhostNGram.checkLocal c2816M c2816S 1) c2816t.values = true := by
  decide +kernel
noncomputable def c2816 : VerifiedNonhalting4 := ⟨c2816M,
  GhostNGram.check_neverHalts c2816M c2816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2816t_closed)⟩
noncomputable def c2817M : Machine 4 := unpackMachine4 24296275217
noncomputable def c2817tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccbcfd0ff7c3d00c0cf00304cfd
noncomputable def c2817tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffffef3f83fe3ffbc33
noncomputable def c2817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2817tl c2817tr
noncomputable def c2817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2817t⟩
theorem c2817tl_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817tl.values = true := by
  decide +kernel
theorem c2817tr_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817tr.values = true := by
  decide +kernel
theorem c2817t_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2817tl c2817tr (by decide +kernel) c2817tl_closed c2817tr_closed
noncomputable def c2817 : VerifiedNonhalting4 := ⟨c2817M,
  GhostNGram.check_neverHalts c2817M c2817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2817t_closed)⟩
noncomputable def c2818M : Machine 4 := unpackMachine4 23083475217
noncomputable def c2818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff0ffbc3f33f8332f0fbcfe0ff4cfdf3f4cf000c3c300307c32
noncomputable def c2818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2818t⟩
theorem c2818t_closed : every (GhostNGram.checkLocal c2818M c2818S 1) c2818t.values = true := by
  decide +kernel
noncomputable def c2818 : VerifiedNonhalting4 := ⟨c2818M,
  GhostNGram.check_neverHalts c2818M c2818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2818t_closed)⟩
noncomputable def c2819M : Machine 4 := unpackMachine4 23099475457
noncomputable def c2819tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33203fc803fd3cff4fffd0fff000c1000c030f00cff0f0fd
noncomputable def c2819tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3ffffffff03f0c3fff0ff03ff83ffe00ff833fe3cff8fffe
noncomputable def c2819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c2819tl c2819tr
noncomputable def c2819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2819t⟩
theorem c2819tl_closed : every (GhostNGram.checkLocal c2819M c2819S 2) c2819tl.values = true := by
  decide +kernel
theorem c2819tr_closed : every (GhostNGram.checkLocal c2819M c2819S 2) c2819tr.values = true := by
  decide +kernel
theorem c2819t_closed : every (GhostNGram.checkLocal c2819M c2819S 2) c2819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c2819tl c2819tr (by decide +kernel) c2819tl_closed c2819tr_closed
noncomputable def c2819 : VerifiedNonhalting4 := ⟨c2819M,
  GhostNGram.check_neverHalts c2819M c2819S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2819t_closed)⟩
noncomputable def c2820M : Machine 4 := unpackMachine4 23099475497
noncomputable def c2820tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc80c10ff4cfc00c0cf03fc0ffc
noncomputable def c2820tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f33f83fe3ff8cff
noncomputable def c2820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2820tl c2820tr
noncomputable def c2820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2820t⟩
theorem c2820tl_closed : every (GhostNGram.checkLocal c2820M c2820S 1) c2820tl.values = true := by
  decide +kernel
theorem c2820tr_closed : every (GhostNGram.checkLocal c2820M c2820S 1) c2820tr.values = true := by
  decide +kernel
theorem c2820t_closed : every (GhostNGram.checkLocal c2820M c2820S 1) c2820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2820tl c2820tr (by decide +kernel) c2820tl_closed c2820tr_closed
noncomputable def c2820 : VerifiedNonhalting4 := ⟨c2820M,
  GhostNGram.check_neverHalts c2820M c2820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2820t_closed)⟩
noncomputable def c2821M : Machine 4 := unpackMachine4 23230675217
noncomputable def c2821t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3c303f83fe30fc0fd0ff4ff000c0cf00304332
noncomputable def c2821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2821t⟩
theorem c2821t_closed : every (GhostNGram.checkLocal c2821M c2821S 1) c2821t.values = true := by
  decide +kernel
noncomputable def c2821 : VerifiedNonhalting4 := ⟨c2821M,
  GhostNGram.check_neverHalts c2821M c2821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2821t_closed)⟩
noncomputable def c2822M : Machine 4 := unpackMachine4 24385875457
noncomputable def c2822t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ff00ffc033203f0cf03f0030430fd000c030f000ff003fd
noncomputable def c2822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c2822t⟩
theorem c2822t_closed : every (GhostNGram.checkLocal c2822M c2822S 2) c2822t.values = true := by
  decide +kernel
noncomputable def c2822 : VerifiedNonhalting4 := ⟨c2822M,
  GhostNGram.check_neverHalts c2822M c2822S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2822t_closed)⟩
noncomputable def c2823M : Machine 4 := unpackMachine4 24385875497
noncomputable def c2823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03fc3c330fccff0ff43fc0304ff000c0cf003f0332
noncomputable def c2823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2823t⟩
theorem c2823t_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823t.values = true := by
  decide +kernel
noncomputable def c2823 : VerifiedNonhalting4 := ⟨c2823M,
  GhostNGram.check_neverHalts c2823M c2823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2823t_closed)⟩
noncomputable def c2824M : Machine 4 := unpackMachine4 24520275217
noncomputable def c2824tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307ff00307cf000c0c3033c0ff0
noncomputable def c2824tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccb0320ccb3fd03f70fd0ff4ffd
noncomputable def c2824tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2824tll c2824tlr
noncomputable def c2824trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0f3ce033b0ce0f38c03
noncomputable def c2824trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c2824tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c2824trl c2824trr
noncomputable def c2824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2824tl c2824tr
noncomputable def c2824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2824t⟩
theorem c2824tll_closed : every (GhostNGram.checkLocal c2824M c2824S 1) c2824tll.values = true := by
  decide +kernel
theorem c2824tlr_closed : every (GhostNGram.checkLocal c2824M c2824S 1) c2824tlr.values = true := by
  decide +kernel
theorem c2824tl_closed : every (GhostNGram.checkLocal c2824M c2824S 1) c2824tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2824tll c2824tlr (by decide +kernel) c2824tll_closed c2824tlr_closed
theorem c2824trl_closed : every (GhostNGram.checkLocal c2824M c2824S 1) c2824trl.values = true := by
  decide +kernel
theorem c2824trr_closed : every (GhostNGram.checkLocal c2824M c2824S 1) c2824trr.values = true := by
  decide +kernel
theorem c2824tr_closed : every (GhostNGram.checkLocal c2824M c2824S 1) c2824tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c2824trl c2824trr (by decide +kernel) c2824trl_closed c2824trr_closed
theorem c2824t_closed : every (GhostNGram.checkLocal c2824M c2824S 1) c2824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2824tl c2824tr (by decide +kernel) c2824tl_closed c2824tr_closed
noncomputable def c2824 : VerifiedNonhalting4 := ⟨c2824M,
  GhostNGram.check_neverHalts c2824M c2824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2824t_closed)⟩
noncomputable def c2825M : Machine 4 := unpackMachine4 24523475217
noncomputable def c2825tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203f43fd00c8ff000c0c3033c00c1
noncomputable def c2825tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcc3f03383ce0f0c0ff
noncomputable def c2825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c2825tl c2825tr
noncomputable def c2825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2825t⟩
theorem c2825tl_closed : every (GhostNGram.checkLocal c2825M c2825S 1) c2825tl.values = true := by
  decide +kernel
theorem c2825tr_closed : every (GhostNGram.checkLocal c2825M c2825S 1) c2825tr.values = true := by
  decide +kernel
theorem c2825t_closed : every (GhostNGram.checkLocal c2825M c2825S 1) c2825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c2825tl c2825tr (by decide +kernel) c2825tl_closed c2825tr_closed
noncomputable def c2825 : VerifiedNonhalting4 := ⟨c2825M,
  GhostNGram.check_neverHalts c2825M c2825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2825t_closed)⟩
noncomputable def c2826M : Machine 4 := unpackMachine4 24526675217
noncomputable def c2826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x383fd00c83323fc00c100c0c3033c00fd
noncomputable def c2826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3ff0f0c03f0f38003030cc3f
noncomputable def c2826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2826tl c2826tr
noncomputable def c2826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2826t⟩
theorem c2826tl_closed : every (GhostNGram.checkLocal c2826M c2826S 1) c2826tl.values = true := by
  decide +kernel
theorem c2826tr_closed : every (GhostNGram.checkLocal c2826M c2826S 1) c2826tr.values = true := by
  decide +kernel
theorem c2826t_closed : every (GhostNGram.checkLocal c2826M c2826S 1) c2826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2826tl c2826tr (by decide +kernel) c2826tl_closed c2826tr_closed
noncomputable def c2826 : VerifiedNonhalting4 := ⟨c2826M,
  GhostNGram.check_neverHalts c2826M c2826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2826t_closed)⟩
noncomputable def c2827M : Machine 4 := unpackMachine4 24552275217
noncomputable def c2827tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c304c3df3c0ff000c0c3033c3ff0
noncomputable def c2827tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf32c0c8332ccc8ffd33f43fdcff7ffd
noncomputable def c2827tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2827tll c2827tlr
noncomputable def c2827trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0f3fe03fb0fe0ffbc03
noncomputable def c2827trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfff0fc0ffc3ffcff
noncomputable def c2827tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c2827trl c2827trr
noncomputable def c2827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2827tl c2827tr
noncomputable def c2827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2827t⟩
theorem c2827tll_closed : every (GhostNGram.checkLocal c2827M c2827S 1) c2827tll.values = true := by
  decide +kernel
theorem c2827tlr_closed : every (GhostNGram.checkLocal c2827M c2827S 1) c2827tlr.values = true := by
  decide +kernel
theorem c2827tl_closed : every (GhostNGram.checkLocal c2827M c2827S 1) c2827tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2827tll c2827tlr (by decide +kernel) c2827tll_closed c2827tlr_closed
theorem c2827trl_closed : every (GhostNGram.checkLocal c2827M c2827S 1) c2827trl.values = true := by
  decide +kernel
theorem c2827trr_closed : every (GhostNGram.checkLocal c2827M c2827S 1) c2827trr.values = true := by
  decide +kernel
theorem c2827tr_closed : every (GhostNGram.checkLocal c2827M c2827S 1) c2827tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c2827trl c2827trr (by decide +kernel) c2827trl_closed c2827trr_closed
theorem c2827t_closed : every (GhostNGram.checkLocal c2827M c2827S 1) c2827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2827tl c2827tr (by decide +kernel) c2827tl_closed c2827tr_closed
noncomputable def c2827 : VerifiedNonhalting4 := ⟨c2827M,
  GhostNGram.check_neverHalts c2827M c2827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2827t_closed)⟩
noncomputable def c2828M : Machine 4 := unpackMachine4 24555475217
noncomputable def c2828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3e0ff7c320cc80c133f4cf000c3c303fc3cfd
noncomputable def c2828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffffe0f0c3fe33fbcfe3ffbc3f
noncomputable def c2828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2828tl c2828tr
noncomputable def c2828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2828t⟩
theorem c2828tl_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828tl.values = true := by
  decide +kernel
theorem c2828tr_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828tr.values = true := by
  decide +kernel
theorem c2828t_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2828tl c2828tr (by decide +kernel) c2828tl_closed c2828tr_closed
noncomputable def c2828 : VerifiedNonhalting4 := ⟨c2828M,
  GhostNGram.check_neverHalts c2828M c2828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2828t_closed)⟩
noncomputable def c2829M : Machine 4 := unpackMachine4 24558675217
noncomputable def c2829t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03fc3c330fccff03f83fd0cc8ff000c0cf003043fe
noncomputable def c2829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2829t⟩
theorem c2829t_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829t.values = true := by
  decide +kernel
noncomputable def c2829 : VerifiedNonhalting4 := ⟨c2829M,
  GhostNGram.check_neverHalts c2829M c2829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2829t_closed)⟩
noncomputable def c2830M : Machine 4 := unpackMachine4 25025875237
noncomputable def c2830tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33000cc030ff000c0cf0f3c3ff0
noncomputable def c2830tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307fcc03073cc3333ccc0f30fcc
noncomputable def c2830tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c2830tll c2830tlr
noncomputable def c2830trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf32fcc8332cff4ffdfff7332
noncomputable def c2830trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff3fcfff333fc3ff
noncomputable def c2830tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2830trl c2830trr
noncomputable def c2830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2830tl c2830tr
noncomputable def c2830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2830t⟩
theorem c2830tll_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830tll.values = true := by
  decide +kernel
theorem c2830tlr_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830tlr.values = true := by
  decide +kernel
theorem c2830tl_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c2830tll c2830tlr (by decide +kernel) c2830tll_closed c2830tlr_closed
theorem c2830trl_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830trl.values = true := by
  decide +kernel
theorem c2830trr_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830trr.values = true := by
  decide +kernel
theorem c2830tr_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2830trl c2830trr (by decide +kernel) c2830trl_closed c2830trr_closed
theorem c2830t_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2830tl c2830tr (by decide +kernel) c2830tl_closed c2830tr_closed
noncomputable def c2830 : VerifiedNonhalting4 := ⟨c2830M,
  GhostNGram.check_neverHalts c2830M c2830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2830t_closed)⟩
noncomputable def c2831M : Machine 4 := unpackMachine4 25025875457
noncomputable def c2831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40c1f0f4cfd3fc0cfc00c3c3033c0ffc
noncomputable def c2831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3ffff4332f0cccff
noncomputable def c2831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2831tl c2831tr
noncomputable def c2831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2831t⟩
theorem c2831tl_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831tl.values = true := by
  decide +kernel
theorem c2831tr_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831tr.values = true := by
  decide +kernel
theorem c2831t_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2831tl c2831tr (by decide +kernel) c2831tl_closed c2831tr_closed
noncomputable def c2831 : VerifiedNonhalting4 := ⟨c2831M,
  GhostNGram.check_neverHalts c2831M c2831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2831t_closed)⟩
noncomputable def c2832M : Machine 4 := unpackMachine4 25089875217
noncomputable def c2832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3f3f0ffcff3ff4cfd0ff4ff000c0cf00304332
noncomputable def c2832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2832t⟩
theorem c2832t_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832t.values = true := by
  decide +kernel
noncomputable def c2832 : VerifiedNonhalting4 := ⟨c2832M,
  GhostNGram.check_neverHalts c2832M c2832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2832t_closed)⟩
noncomputable def c2833M : Machine 4 := unpackMachine4 25160275217
noncomputable def c2833tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40c1c30703df3c0ff000c3c3033c3ff0
noncomputable def c2833tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf32f0c8332ccc8ffdf3f43fdcff7ffd
noncomputable def c2833tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2833tll c2833tlr
noncomputable def c2833trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcffce333bcce3f38c33
noncomputable def c2833trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfff0fc0ffc3ffcff
noncomputable def c2833tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c2833trl c2833trr
noncomputable def c2833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2833tl c2833tr
noncomputable def c2833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2833t⟩
theorem c2833tll_closed : every (GhostNGram.checkLocal c2833M c2833S 1) c2833tll.values = true := by
  decide +kernel
theorem c2833tlr_closed : every (GhostNGram.checkLocal c2833M c2833S 1) c2833tlr.values = true := by
  decide +kernel
theorem c2833tl_closed : every (GhostNGram.checkLocal c2833M c2833S 1) c2833tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2833tll c2833tlr (by decide +kernel) c2833tll_closed c2833tlr_closed
theorem c2833trl_closed : every (GhostNGram.checkLocal c2833M c2833S 1) c2833trl.values = true := by
  decide +kernel
theorem c2833trr_closed : every (GhostNGram.checkLocal c2833M c2833S 1) c2833trr.values = true := by
  decide +kernel
theorem c2833tr_closed : every (GhostNGram.checkLocal c2833M c2833S 1) c2833tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c2833trl c2833trr (by decide +kernel) c2833trl_closed c2833trr_closed
theorem c2833t_closed : every (GhostNGram.checkLocal c2833M c2833S 1) c2833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2833tl c2833tr (by decide +kernel) c2833tl_closed c2833tr_closed
noncomputable def c2833 : VerifiedNonhalting4 := ⟨c2833M,
  GhostNGram.check_neverHalts c2833M c2833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2833t_closed)⟩
noncomputable def c2834M : Machine 4 := unpackMachine4 25163475217
noncomputable def c2834tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40c1c3040fdf3c0ff000c0c3033c3ff0
noncomputable def c2834tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc038f32fcc800e00c8332cff4ffdfff7332
noncomputable def c2834tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2834tll c2834tlr
noncomputable def c2834trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcffce0fcf3f30f3b3cec338ccef338fce
noncomputable def c2834trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccff30fc0ffc3ffcff
noncomputable def c2834tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2834trl c2834trr
noncomputable def c2834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2834tl c2834tr
noncomputable def c2834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2834t⟩
theorem c2834tll_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834tll.values = true := by
  decide +kernel
theorem c2834tlr_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834tlr.values = true := by
  decide +kernel
theorem c2834tl_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2834tll c2834tlr (by decide +kernel) c2834tll_closed c2834tlr_closed
theorem c2834trl_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834trl.values = true := by
  decide +kernel
theorem c2834trr_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834trr.values = true := by
  decide +kernel
theorem c2834tr_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2834trl c2834trr (by decide +kernel) c2834trl_closed c2834trr_closed
theorem c2834t_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2834tl c2834tr (by decide +kernel) c2834tl_closed c2834tr_closed
noncomputable def c2834 : VerifiedNonhalting4 := ⟨c2834M,
  GhostNGram.check_neverHalts c2834M c2834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2834t_closed)⟩
noncomputable def c2835M : Machine 4 := unpackMachine4 25166675217
noncomputable def c2835tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40c1c304cfdf3c0ff000c3c3033c3ff0
noncomputable def c2835tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0eccc8f32fcc8c32cff4ffdfff4332
noncomputable def c2835tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2835tll c2835tlr
noncomputable def c2835trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3f3cc3f3cfcf033f338fceff38cf3
noncomputable def c2835trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccffc0ffc3fc3ffcff
noncomputable def c2835tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2835trl c2835trr
noncomputable def c2835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2835tl c2835tr
noncomputable def c2835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2835t⟩
theorem c2835tll_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835tll.values = true := by
  decide +kernel
theorem c2835tlr_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835tlr.values = true := by
  decide +kernel
theorem c2835tl_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2835tll c2835tlr (by decide +kernel) c2835tll_closed c2835tlr_closed
theorem c2835trl_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835trl.values = true := by
  decide +kernel
theorem c2835trr_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835trr.values = true := by
  decide +kernel
theorem c2835tr_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2835trl c2835trr (by decide +kernel) c2835trl_closed c2835trr_closed
theorem c2835t_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2835tl c2835tr (by decide +kernel) c2835tl_closed c2835tr_closed
noncomputable def c2835 : VerifiedNonhalting4 := ⟨c2835M,
  GhostNGram.check_neverHalts c2835M c2835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2835t_closed)⟩
noncomputable def c2836M : Machine 4 := unpackMachine4 25176275217
noncomputable def c2836tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03bc320ccbcfdfcf4cfd0ff433d30f7c3d3fc0030f0c0cf00304f3d
noncomputable def c2836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffff3f0ffcff0fcccf3f3cffcef338fcef0ccff3
noncomputable def c2836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2836tl c2836tr
noncomputable def c2836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2836t⟩
theorem c2836tl_closed : every (GhostNGram.checkLocal c2836M c2836S 1) c2836tl.values = true := by
  decide +kernel
theorem c2836tr_closed : every (GhostNGram.checkLocal c2836M c2836S 1) c2836tr.values = true := by
  decide +kernel
theorem c2836t_closed : every (GhostNGram.checkLocal c2836M c2836S 1) c2836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2836tl c2836tr (by decide +kernel) c2836tl_closed c2836tr_closed
noncomputable def c2836 : VerifiedNonhalting4 := ⟨c2836M,
  GhostNGram.check_neverHalts c2836M c2836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2836t_closed)⟩
noncomputable def c2837M : Machine 4 := unpackMachine4 25192275217
noncomputable def c2837tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffdf0c8cfdf3f43fd3fc00c100c3c3033c3c3d
noncomputable def c2837tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3f33f8ffef0cccff
noncomputable def c2837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2837tl c2837tr
noncomputable def c2837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2837t⟩
theorem c2837tl_closed : every (GhostNGram.checkLocal c2837M c2837S 1) c2837tl.values = true := by
  decide +kernel
theorem c2837tr_closed : every (GhostNGram.checkLocal c2837M c2837S 1) c2837tr.values = true := by
  decide +kernel
theorem c2837t_closed : every (GhostNGram.checkLocal c2837M c2837S 1) c2837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2837tl c2837tr (by decide +kernel) c2837tl_closed c2837tr_closed
noncomputable def c2837 : VerifiedNonhalting4 := ⟨c2837M,
  GhostNGram.check_neverHalts c2837M c2837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2837t_closed)⟩
noncomputable def c2838M : Machine 4 := unpackMachine4 25195475217
noncomputable def c2838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332f0fbcfd0ff7c323fc00c100c3c3033c0cfd
noncomputable def c2838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3ff3f8ffefff8cff
noncomputable def c2838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2838tl c2838tr
noncomputable def c2838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2838t⟩
theorem c2838tl_closed : every (GhostNGram.checkLocal c2838M c2838S 1) c2838tl.values = true := by
  decide +kernel
theorem c2838tr_closed : every (GhostNGram.checkLocal c2838M c2838S 1) c2838tr.values = true := by
  decide +kernel
theorem c2838t_closed : every (GhostNGram.checkLocal c2838M c2838S 1) c2838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2838tl c2838tr (by decide +kernel) c2838tl_closed c2838tr_closed
noncomputable def c2838 : VerifiedNonhalting4 := ⟨c2838M,
  GhostNGram.check_neverHalts c2838M c2838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2838t_closed)⟩
noncomputable def c2839M : Machine 4 := unpackMachine4 25198675217
noncomputable def c2839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3f3f0ffcff33f83fd0cc8ff000c0cf00304ffe
noncomputable def c2839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2839t⟩
theorem c2839t_closed : every (GhostNGram.checkLocal c2839M c2839S 1) c2839t.values = true := by
  decide +kernel
noncomputable def c2839 : VerifiedNonhalting4 := ⟨c2839M,
  GhostNGram.check_neverHalts c2839M c2839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2839t_closed)⟩
noncomputable def c2840M : Machine 4 := unpackMachine4 25473875237
noncomputable def c2840tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x788db7d4c3eb8000f8d23ae0003e34d722000eae00038003a90000000006039c50000180d73800014300038db7d24
noncomputable def c2840tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3eb801d73140000075c9dd738000dca631d006de5c8c6236df53007d006de5c3c7401b79700000003201
noncomputable def c2840tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1037383204172) c2840tll c2840tlr
noncomputable def c2840trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8eb801ba3ca318b6f38ea3eb801ba3c8078b6f38ea00000190e0800036e9382000edbce3a8f18b6f38ea
noncomputable def c2840trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8c7436de7cc07d0db79f33c7436de7ccfae006dbe70032000db5f5cc80036d7000001b6f9e3ae006dbe7
noncomputable def c2840tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14382211) c2840trl c2840trr
noncomputable def c2840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2451889937605) c2840tl c2840tr
noncomputable def c2840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1b6e01b40018000), (unpackWindows 11 3 5 0x1ae723ae1f5c8c7478e807d46313c6203c40038000), c2840t⟩
theorem c2840tll_closed : every (GhostNGram.checkLocal c2840M c2840S 2) c2840tll.values = true := by
  decide +kernel
theorem c2840tlr_closed : every (GhostNGram.checkLocal c2840M c2840S 2) c2840tlr.values = true := by
  decide +kernel
theorem c2840tl_closed : every (GhostNGram.checkLocal c2840M c2840S 2) c2840tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1037383204172) c2840tll c2840tlr (by decide +kernel) c2840tll_closed c2840tlr_closed
theorem c2840trl_closed : every (GhostNGram.checkLocal c2840M c2840S 2) c2840trl.values = true := by
  decide +kernel
theorem c2840trr_closed : every (GhostNGram.checkLocal c2840M c2840S 2) c2840trr.values = true := by
  decide +kernel
theorem c2840tr_closed : every (GhostNGram.checkLocal c2840M c2840S 2) c2840tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14382211) c2840trl c2840trr (by decide +kernel) c2840trl_closed c2840trr_closed
theorem c2840t_closed : every (GhostNGram.checkLocal c2840M c2840S 2) c2840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2451889937605) c2840tl c2840tr (by decide +kernel) c2840tl_closed c2840tr_closed
noncomputable def c2840 : VerifiedNonhalting4 := ⟨c2840M,
  GhostNGram.check_neverHalts c2840M c2840S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2840t_closed)⟩
noncomputable def c2841M : Machine 4 := unpackMachine4 25473875437
noncomputable def c2841tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc133f7cfc3ff3ffc3fc3c3c00c3c3033c0cfc
noncomputable def c2841tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3f0ff43320fc8cff
noncomputable def c2841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2841tl c2841tr
noncomputable def c2841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2841t⟩
theorem c2841tl_closed : every (GhostNGram.checkLocal c2841M c2841S 1) c2841tl.values = true := by
  decide +kernel
theorem c2841tr_closed : every (GhostNGram.checkLocal c2841M c2841S 1) c2841tr.values = true := by
  decide +kernel
theorem c2841t_closed : every (GhostNGram.checkLocal c2841M c2841S 1) c2841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2841tl c2841tr (by decide +kernel) c2841tl_closed c2841tr_closed
noncomputable def c2841 : VerifiedNonhalting4 := ⟨c2841M,
  GhostNGram.check_neverHalts c2841M c2841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2841t_closed)⟩
noncomputable def c2842M : Machine 4 := unpackMachine4 25473875457
noncomputable def c2842tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc80ff33cff4fffd00cc800c13c3f433fc000c030f00fff003fd
noncomputable def c2842tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff03ffc3fff00ffc33ff0c3fcf0fffc3fcf3ff
noncomputable def c2842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c2842tl c2842tr
noncomputable def c2842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2842t⟩
theorem c2842tl_closed : every (GhostNGram.checkLocal c2842M c2842S 2) c2842tl.values = true := by
  decide +kernel
theorem c2842tr_closed : every (GhostNGram.checkLocal c2842M c2842S 2) c2842tr.values = true := by
  decide +kernel
theorem c2842t_closed : every (GhostNGram.checkLocal c2842M c2842S 2) c2842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c2842tl c2842tr (by decide +kernel) c2842tl_closed c2842tr_closed
noncomputable def c2842 : VerifiedNonhalting4 := ⟨c2842M,
  GhostNGram.check_neverHalts c2842M c2842S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2842t_closed)⟩
noncomputable def c2843M : Machine 4 := unpackMachine4 25473875497
noncomputable def c2843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0fcfc3ff3fc33203043fd33f003033c0ff03ff03f2
noncomputable def c2843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2843t⟩
theorem c2843t_closed : every (GhostNGram.checkLocal c2843M c2843S 1) c2843t.values = true := by
  decide +kernel
noncomputable def c2843 : VerifiedNonhalting4 := ⟨c2843M,
  GhostNGram.check_neverHalts c2843M c2843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2843t_closed)⟩
noncomputable def c2844M : Machine 4 := unpackMachine4 1907237
noncomputable def c2844tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff703fd00304f3ccfcf3300c10cf30c0ccf033330f0000c030f0c003333cc
noncomputable def c2844tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff2fffc83ff233fcbcff2cffcbc33203fcb0332f0ff4033230ccb0ff2
noncomputable def c2844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c2844tl c2844tr
noncomputable def c2844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2844t⟩
theorem c2844tl_closed : every (GhostNGram.checkLocal c2844M c2844S 2) c2844tl.values = true := by
  decide +kernel
theorem c2844tr_closed : every (GhostNGram.checkLocal c2844M c2844S 2) c2844tr.values = true := by
  decide +kernel
theorem c2844t_closed : every (GhostNGram.checkLocal c2844M c2844S 2) c2844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c2844tl c2844tr (by decide +kernel) c2844tl_closed c2844tr_closed
noncomputable def c2844 : VerifiedNonhalting4 := ⟨c2844M,
  GhostNGram.check_neverHalts c2844M c2844S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2844t_closed)⟩
noncomputable def c2845M : Machine 4 := unpackMachine4 1294707257
noncomputable def c2845tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcccf333c0c0030c0c0333cf03fc3c3000c0c3033c3ff0
noncomputable def c2845tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ff70fdc0f40fd33f40c1c3040013f33fccc00403d
noncomputable def c2845tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c2845tll c2845tlr
noncomputable def c2845trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f233cbf32ccc8f3203c8c32f0c80323ff7ffdc0c8332
noncomputable def c2845trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfff380cfc33c3cecf38ff20fcb3f2ffc8fce
noncomputable def c2845tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2845trl c2845trr
noncomputable def c2845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2845tl c2845tr
noncomputable def c2845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2845t⟩
theorem c2845tll_closed : every (GhostNGram.checkLocal c2845M c2845S 1) c2845tll.values = true := by
  decide +kernel
theorem c2845tlr_closed : every (GhostNGram.checkLocal c2845M c2845S 1) c2845tlr.values = true := by
  decide +kernel
theorem c2845tl_closed : every (GhostNGram.checkLocal c2845M c2845S 1) c2845tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c2845tll c2845tlr (by decide +kernel) c2845tll_closed c2845tlr_closed
theorem c2845trl_closed : every (GhostNGram.checkLocal c2845M c2845S 1) c2845trl.values = true := by
  decide +kernel
theorem c2845trr_closed : every (GhostNGram.checkLocal c2845M c2845S 1) c2845trr.values = true := by
  decide +kernel
theorem c2845tr_closed : every (GhostNGram.checkLocal c2845M c2845S 1) c2845tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2845trl c2845trr (by decide +kernel) c2845trl_closed c2845trr_closed
theorem c2845t_closed : every (GhostNGram.checkLocal c2845M c2845S 1) c2845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2845tl c2845tr (by decide +kernel) c2845tl_closed c2845tr_closed
noncomputable def c2845 : VerifiedNonhalting4 := ⟨c2845M,
  GhostNGram.check_neverHalts c2845M c2845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2845t_closed)⟩
noncomputable def c2846M : Machine 4 := unpackMachine4 7694707257
noncomputable def c2846tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0cfc33cf03fc3ff03cc3f3000c3c300cc0cf0
noncomputable def c2846tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333d03f70c1cf0703dc007301f330fccff300c1
noncomputable def c2846tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2846tll c2846tlr
noncomputable def c2846trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fcc8c32f0c8332cff4ffd33f7cfd0ff7ffd
noncomputable def c2846trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3ffce033f0cfffc83cef3c83f23fc8fce
noncomputable def c2846tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2846trl c2846trr
noncomputable def c2846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2846tl c2846tr
noncomputable def c2846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2846t⟩
theorem c2846tll_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846tll.values = true := by
  decide +kernel
theorem c2846tlr_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846tlr.values = true := by
  decide +kernel
theorem c2846tl_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2846tll c2846tlr (by decide +kernel) c2846tll_closed c2846tlr_closed
theorem c2846trl_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846trl.values = true := by
  decide +kernel
theorem c2846trr_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846trr.values = true := by
  decide +kernel
theorem c2846tr_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2846trl c2846trr (by decide +kernel) c2846trl_closed c2846trr_closed
theorem c2846t_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2846tl c2846tr (by decide +kernel) c2846tl_closed c2846tr_closed
noncomputable def c2846 : VerifiedNonhalting4 := ⟨c2846M,
  GhostNGram.check_neverHalts c2846M c2846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2846t_closed)⟩
noncomputable def c2847M : Machine 4 := unpackMachine4 20494707257
noncomputable def c2847tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccffc3c0c33303f000c3c3033c0ff0
noncomputable def c2847tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70fd33f43c1ff33001030703d
noncomputable def c2847tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c2847tll c2847tlr
noncomputable def c2847trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20cc8cf2f3c8c32cff4ffdfff7c32
noncomputable def c2847trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffffceffc83ce3f380ff
noncomputable def c2847tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2847trl c2847trr
noncomputable def c2847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2847tl c2847tr
noncomputable def c2847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2847t⟩
theorem c2847tll_closed : every (GhostNGram.checkLocal c2847M c2847S 1) c2847tll.values = true := by
  decide +kernel
theorem c2847tlr_closed : every (GhostNGram.checkLocal c2847M c2847S 1) c2847tlr.values = true := by
  decide +kernel
theorem c2847tl_closed : every (GhostNGram.checkLocal c2847M c2847S 1) c2847tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c2847tll c2847tlr (by decide +kernel) c2847tll_closed c2847tlr_closed
theorem c2847trl_closed : every (GhostNGram.checkLocal c2847M c2847S 1) c2847trl.values = true := by
  decide +kernel
theorem c2847trr_closed : every (GhostNGram.checkLocal c2847M c2847S 1) c2847trr.values = true := by
  decide +kernel
theorem c2847tr_closed : every (GhostNGram.checkLocal c2847M c2847S 1) c2847tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2847trl c2847trr (by decide +kernel) c2847trl_closed c2847trr_closed
theorem c2847t_closed : every (GhostNGram.checkLocal c2847M c2847S 1) c2847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2847tl c2847tr (by decide +kernel) c2847tl_closed c2847tr_closed
noncomputable def c2847 : VerifiedNonhalting4 := ⟨c2847M,
  GhostNGram.check_neverHalts c2847M c2847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2847t_closed)⟩
noncomputable def c2848M : Machine 4 := unpackMachine4 3870707257
noncomputable def c2848tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x307f3ccf000733ccfc33033cc3cf3330ccfc03030cccc3c00030fc0c030f03c030f0cc
noncomputable def c2848tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc33200ccb03323c0c8c3fdf0ff7f03200ff4f0fdfc3f4c0fd300f7c03df03f703fd
noncomputable def c2848tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c2848tll c2848tlr
noncomputable def c2848trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3fcb0ff233fcbf3f2ccfc8f3f203fcbc3f2c0fc8c3f2fc3c830f2cc3c8f0f200fc833f2
noncomputable def c2848trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff0fcfc3cff0ff3c3f0f0f33c3c3f0ffcf3b33ce3cf3bfff2cffc8fff20cf380f0f
noncomputable def c2848tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c2848trl c2848trr
noncomputable def c2848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246578) c2848tl c2848tr
noncomputable def c2848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2848t⟩
theorem c2848tll_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848tll.values = true := by
  decide +kernel
theorem c2848tlr_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848tlr.values = true := by
  decide +kernel
theorem c2848tl_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c2848tll c2848tlr (by decide +kernel) c2848tll_closed c2848tlr_closed
theorem c2848trl_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848trl.values = true := by
  decide +kernel
theorem c2848trr_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848trr.values = true := by
  decide +kernel
theorem c2848tr_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c2848trl c2848trr (by decide +kernel) c2848trl_closed c2848trr_closed
theorem c2848t_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246578) c2848tl c2848tr (by decide +kernel) c2848tl_closed c2848tr_closed
noncomputable def c2848 : VerifiedNonhalting4 := ⟨c2848M,
  GhostNGram.check_neverHalts c2848M c2848S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2848t_closed)⟩
noncomputable def c2849M : Machine 4 := unpackMachine4 7710707257
noncomputable def c2849tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf61b5d30003ce8d74c3ad73a59c90075d2c372401d6d9d1c90003806d74c3ad60001c90003d2c369000013a5a0716b58000690000000006000004e96180000e000da400758003724
noncomputable def c2849tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xeb5800d9ad01d6d9b66b4000006d99d3adc0001234eb74e9648d000161b66756b700002010000000c804005b6746e83ad736cdb80eb5d1b36e05ad6d9d1ba000052c3201
noncomputable def c2849tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1010795493088) c2849tll c2849tlr
noncomputable def c2849trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xdb3382000146cce0800000643825adcd9d35640083674d5900016190e08eb701b3c513add36cf14407752c34b53ad73a366b407700034b501dcd9d12d4eb751b3c51
noncomputable def c2849trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3674b1f000ed9d2cbceb5ce9a5ba01d74b256e8075b6785ba00013a6970800380695ba000f61a56e8eb580045ba000f36ce8b8075d1b3a2e01d600256e8003ce895ba
noncomputable def c2849tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31542950446) c2849trl c2849trr
noncomputable def c2849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82368941) c2849tl c2849tr
noncomputable def c2849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x4e966ce946ce6d981b39d1ad9b6c36806d001b4b0c0018000), (unpackWindows 4 3 5 0x3ad603ac0038000), c2849t⟩
theorem c2849tll_closed : every (GhostNGram.checkLocal c2849M c2849S 2) c2849tll.values = true := by
  decide +kernel
theorem c2849tlr_closed : every (GhostNGram.checkLocal c2849M c2849S 2) c2849tlr.values = true := by
  decide +kernel
theorem c2849tl_closed : every (GhostNGram.checkLocal c2849M c2849S 2) c2849tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1010795493088) c2849tll c2849tlr (by decide +kernel) c2849tll_closed c2849tlr_closed
theorem c2849trl_closed : every (GhostNGram.checkLocal c2849M c2849S 2) c2849trl.values = true := by
  decide +kernel
theorem c2849trr_closed : every (GhostNGram.checkLocal c2849M c2849S 2) c2849trr.values = true := by
  decide +kernel
theorem c2849tr_closed : every (GhostNGram.checkLocal c2849M c2849S 2) c2849tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31542950446) c2849trl c2849trr (by decide +kernel) c2849trl_closed c2849trr_closed
theorem c2849t_closed : every (GhostNGram.checkLocal c2849M c2849S 2) c2849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82368941) c2849tl c2849tr (by decide +kernel) c2849tl_closed c2849tr_closed
noncomputable def c2849 : VerifiedNonhalting4 := ⟨c2849M,
  GhostNGram.check_neverHalts c2849M c2849S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2849t_closed)⟩
noncomputable def c2850M : Machine 4 := unpackMachine4 16670707257
noncomputable def c2850tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf032fc3f403fd303f400c1f00f4f0fd0cf30f0ccfc33030f0000c3f030fc033c001
noncomputable def c2850tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcffff3f03cfcf3cefcf383f3f03fc8f3f2fcfcbf0f200cc8f0f20cfc833ce
noncomputable def c2850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2850tl c2850tr
noncomputable def c2850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2850t⟩
theorem c2850tl_closed : every (GhostNGram.checkLocal c2850M c2850S 2) c2850tl.values = true := by
  decide +kernel
theorem c2850tr_closed : every (GhostNGram.checkLocal c2850M c2850S 2) c2850tr.values = true := by
  decide +kernel
theorem c2850t_closed : every (GhostNGram.checkLocal c2850M c2850S 2) c2850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2850tl c2850tr (by decide +kernel) c2850tl_closed c2850tr_closed
noncomputable def c2850 : VerifiedNonhalting4 := ⟨c2850M,
  GhostNGram.check_neverHalts c2850M c2850S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2850t_closed)⟩
noncomputable def c2851M : Machine 4 := unpackMachine4 21790707257
noncomputable def c2851tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x16b581b16d83ad716c5b60003c655744000e01b5d10003caad7443ad606c5b60eb5800072401d6000dc900038003690000000006016b58000690000f1955a40075c655724
noncomputable def c2851tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1d6d8b62b4eb5b62d8ad00012ab6274000465589d3ad600362b400046552013adc00012356b7000020101d6d8c9d90eb5b6327640000000c804000006d89d
noncomputable def c2851tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1560622601944) c2851tll c2851tlr
noncomputable def c2851trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x156c4e080004ab138200000190e080004aa4382000036c4e096b745b1b4901dcd8cb3556b701b1b4901dd19552d4eb701b1b493add16c6d24eb73632cd5
noncomputable def c2851trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xd8caa7c003b632aaf3ad6d8d96e8003c6595ba01d719656e800380695ba000f2aa56e8eb580045ba000f16c64b8075c5b192e01d600256e8075b6365ba
noncomputable def c2851tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31542941998) c2851trl c2851trr
noncomputable def c2851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31943832757) c2851tl c2851tr
noncomputable def c2851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x232ab6328b6206c6556b62d00da00340018000), (unpackWindows 4 3 5 0x3ad603ac0038000), c2851t⟩
theorem c2851tll_closed : every (GhostNGram.checkLocal c2851M c2851S 2) c2851tll.values = true := by
  decide +kernel
theorem c2851tlr_closed : every (GhostNGram.checkLocal c2851M c2851S 2) c2851tlr.values = true := by
  decide +kernel
theorem c2851tl_closed : every (GhostNGram.checkLocal c2851M c2851S 2) c2851tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1560622601944) c2851tll c2851tlr (by decide +kernel) c2851tll_closed c2851tlr_closed
theorem c2851trl_closed : every (GhostNGram.checkLocal c2851M c2851S 2) c2851trl.values = true := by
  decide +kernel
theorem c2851trr_closed : every (GhostNGram.checkLocal c2851M c2851S 2) c2851trr.values = true := by
  decide +kernel
theorem c2851tr_closed : every (GhostNGram.checkLocal c2851M c2851S 2) c2851tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31542941998) c2851trl c2851trr (by decide +kernel) c2851trl_closed c2851trr_closed
theorem c2851t_closed : every (GhostNGram.checkLocal c2851M c2851S 2) c2851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31943832757) c2851tl c2851tr (by decide +kernel) c2851tl_closed c2851tr_closed
noncomputable def c2851 : VerifiedNonhalting4 := ⟨c2851M,
  GhostNGram.check_neverHalts c2851M c2851S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2851t_closed)⟩
noncomputable def c2852M : Machine 4 := unpackMachine4 1326707257
noncomputable def c2852tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcccf333c0cc030c0cc333cf03fc3c3000c0c3033c3ff0
noncomputable def c2852tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ff70fdc0f40fd33f40c1c3040013f33fccc00403d
noncomputable def c2852tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c2852tll c2852tlr
noncomputable def c2852trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f233cbf32ccc8f3203c8c32f0c80323ff7ffdc0c8332
noncomputable def c2852trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffff8ccff33c3fecff8ff20fcb3f2ffc8ffe
noncomputable def c2852tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2852trl c2852trr
noncomputable def c2852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2852tl c2852tr
noncomputable def c2852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2852t⟩
theorem c2852tll_closed : every (GhostNGram.checkLocal c2852M c2852S 1) c2852tll.values = true := by
  decide +kernel
theorem c2852tlr_closed : every (GhostNGram.checkLocal c2852M c2852S 1) c2852tlr.values = true := by
  decide +kernel
theorem c2852tl_closed : every (GhostNGram.checkLocal c2852M c2852S 1) c2852tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c2852tll c2852tlr (by decide +kernel) c2852tll_closed c2852tlr_closed
theorem c2852trl_closed : every (GhostNGram.checkLocal c2852M c2852S 1) c2852trl.values = true := by
  decide +kernel
theorem c2852trr_closed : every (GhostNGram.checkLocal c2852M c2852S 1) c2852trr.values = true := by
  decide +kernel
theorem c2852tr_closed : every (GhostNGram.checkLocal c2852M c2852S 1) c2852tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2852trl c2852trr (by decide +kernel) c2852trl_closed c2852trr_closed
theorem c2852t_closed : every (GhostNGram.checkLocal c2852M c2852S 1) c2852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2852tl c2852tr (by decide +kernel) c2852tl_closed c2852tr_closed
noncomputable def c2852 : VerifiedNonhalting4 := ⟨c2852M,
  GhostNGram.check_neverHalts c2852M c2852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2852t_closed)⟩
noncomputable def c2853M : Machine 4 := unpackMachine4 1342707257
noncomputable def c2853tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc333f00c0c33330f0000c3f0300c3c0f00c
noncomputable def c2853tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf3033ccccf30c3ccfc33003ccc0f33c3cc
noncomputable def c2853tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61644) c2853tlll c2853tllr
noncomputable def c2853tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f400fdc03f4c03df000400c1c0307c03d
noncomputable def c2853tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0cbc3fd3c0cb03fd3c3f7f0fd00ff4c3fd
noncomputable def c2853tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c2853tlrl c2853tlrr
noncomputable def c2853tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c2853tll c2853tlr
noncomputable def c2853trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc8f0f2fc3c830f2c0cc8c332f0ccb30f2
noncomputable def c2853trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fcbf3f203fcb33f230fcbc3f20cfc8f3f2
noncomputable def c2853trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c2853trll c2853trlr
noncomputable def c2853trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cff833feccff8fff2f3fc83ff2cffcbfff2
noncomputable def c2853trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff3f3fcf3ff3fcfcf03f3f0fcf33f3c3fcf
noncomputable def c2853trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259070) c2853trrl c2853trrr
noncomputable def c2853tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c2853trl c2853trr
noncomputable def c2853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2853tl c2853tr
noncomputable def c2853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2853t⟩
theorem c2853tlll_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853tlll.values = true := by
  decide +kernel
theorem c2853tllr_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853tllr.values = true := by
  decide +kernel
theorem c2853tll_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61644) c2853tlll c2853tllr (by decide +kernel) c2853tlll_closed c2853tllr_closed
theorem c2853tlrl_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853tlrl.values = true := by
  decide +kernel
theorem c2853tlrr_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853tlrr.values = true := by
  decide +kernel
theorem c2853tlr_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c2853tlrl c2853tlrr (by decide +kernel) c2853tlrl_closed c2853tlrr_closed
theorem c2853tl_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c2853tll c2853tlr (by decide +kernel) c2853tll_closed c2853tlr_closed
theorem c2853trll_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853trll.values = true := by
  decide +kernel
theorem c2853trlr_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853trlr.values = true := by
  decide +kernel
theorem c2853trl_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c2853trll c2853trlr (by decide +kernel) c2853trll_closed c2853trlr_closed
theorem c2853trrl_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853trrl.values = true := by
  decide +kernel
theorem c2853trrr_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853trrr.values = true := by
  decide +kernel
theorem c2853trr_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259070) c2853trrl c2853trrr (by decide +kernel) c2853trrl_closed c2853trrr_closed
theorem c2853tr_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c2853trl c2853trr (by decide +kernel) c2853trl_closed c2853trr_closed
theorem c2853t_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2853tl c2853tr (by decide +kernel) c2853tl_closed c2853tr_closed
noncomputable def c2853 : VerifiedNonhalting4 := ⟨c2853M,
  GhostNGram.check_neverHalts c2853M c2853S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2853t_closed)⟩
noncomputable def c2854M : Machine 4 := unpackMachine4 2622707257
noncomputable def c2854tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3ccfc33033cc3cf33f00c000c3f0300c3c0f0cc
noncomputable def c2854tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3fdfc3f403fd30ff7c0fd00307c03d303f4f0fd
noncomputable def c2854tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245761) c2854tll c2854tlr
noncomputable def c2854trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff23cfcbf3f203fcbf0f2fc0c803323c3c833f2
noncomputable def c2854trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff3c3fcf3ff3ff3fefffc833fe3cff80fcf
noncomputable def c2854tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65522) c2854trl c2854trr
noncomputable def c2854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c2854tl c2854tr
noncomputable def c2854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2854t⟩
theorem c2854tll_closed : every (GhostNGram.checkLocal c2854M c2854S 2) c2854tll.values = true := by
  decide +kernel
theorem c2854tlr_closed : every (GhostNGram.checkLocal c2854M c2854S 2) c2854tlr.values = true := by
  decide +kernel
theorem c2854tl_closed : every (GhostNGram.checkLocal c2854M c2854S 2) c2854tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245761) c2854tll c2854tlr (by decide +kernel) c2854tll_closed c2854tlr_closed
theorem c2854trl_closed : every (GhostNGram.checkLocal c2854M c2854S 2) c2854trl.values = true := by
  decide +kernel
theorem c2854trr_closed : every (GhostNGram.checkLocal c2854M c2854S 2) c2854trr.values = true := by
  decide +kernel
theorem c2854tr_closed : every (GhostNGram.checkLocal c2854M c2854S 2) c2854tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65522) c2854trl c2854trr (by decide +kernel) c2854trl_closed c2854trr_closed
theorem c2854t_closed : every (GhostNGram.checkLocal c2854M c2854S 2) c2854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c2854tl c2854tr (by decide +kernel) c2854tl_closed c2854tr_closed
noncomputable def c2854 : VerifiedNonhalting4 := ⟨c2854M,
  GhostNGram.check_neverHalts c2854M c2854S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2854t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part135
