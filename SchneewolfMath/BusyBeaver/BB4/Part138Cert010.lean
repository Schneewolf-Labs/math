import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def c746M : Machine 4 := unpackMachine4 229451497
noncomputable def c746t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30cc03330ff32ccc8f32c0fb03203370cd030403030c003cc304332
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c746t⟩
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 1) c746t.values = true := by
  decide +kernel
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 229451537
noncomputable def c747tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff000f03f0cfc0ff0c3c0cf000c0c3003c3cf0
noncomputable def c747tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c10ff33fc03f30fc33f0ffc
noncomputable def c747tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c747tll c747tlr
noncomputable def c747trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fccbfcd0ccb3320f373cdff040cdc334fcd
noncomputable def c747trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0ccc3f30cfc3fcfb0fe0cfb33e3cfb3fe
noncomputable def c747tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c747trl c747trr
noncomputable def c747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c747tl c747tr
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c747t⟩
theorem c747tll_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tll.values = true := by
  decide +kernel
theorem c747tlr_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tlr.values = true := by
  decide +kernel
theorem c747tl_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c747tll c747tlr (by decide +kernel) c747tll_closed c747tlr_closed
theorem c747trl_closed : every (GhostNGram.checkLocal c747M c747S 1) c747trl.values = true := by
  decide +kernel
theorem c747trr_closed : every (GhostNGram.checkLocal c747M c747S 1) c747trr.values = true := by
  decide +kernel
theorem c747tr_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c747trl c747trr (by decide +kernel) c747trl_closed c747trr_closed
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 1) c747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c747tl c747tr (by decide +kernel) c747tl_closed c747tr_closed
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 229451557
noncomputable def c748t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3fccb3323ccb03ec3370c1033403c00c0c300304332
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c748t⟩
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 1) c748t.values = true := by
  decide +kernel
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 229451597
noncomputable def c749tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc80cdc3340c100c0c3000f30c1
noncomputable def c749tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30f0c3330f03e3ccbf3200f80c3
noncomputable def c749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c749tl c749tr
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c749t⟩
theorem c749tl_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tl.values = true := by
  decide +kernel
theorem c749tr_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tr.values = true := by
  decide +kernel
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 1) c749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c749tl c749tr (by decide +kernel) c749tl_closed c749tr_closed
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 229459217
noncomputable def c750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3200340cdc3340c100c0c3000070c1
noncomputable def c750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30cc03330ff320ccb3323ccb03e
noncomputable def c750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c750tl c750tr
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c750t⟩
theorem c750tl_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tl.values = true := by
  decide +kernel
theorem c750tr_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tr.values = true := by
  decide +kernel
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 1) c750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c750tl c750tr (by decide +kernel) c750tl_closed c750tr_closed
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 229467217
noncomputable def c751t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc300f8f32fccb03e0cc80cdc3340c100c0c30c307332
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c751t⟩
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  decide +kernel
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 1509475217
noncomputable def c752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30c00fc0f8f32fcc8cc30cc80cdc3340c100c0c30c307332
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c752t⟩
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 1) c752t.values = true := by
  decide +kernel
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 2789475217
noncomputable def c753tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303203370cd00c80c100c0c3000070c1
noncomputable def c753tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc3f30f03eccc8f32fcc8c03
noncomputable def c753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c753tl c753tr
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c753t⟩
theorem c753tl_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tl.values = true := by
  decide +kernel
theorem c753tr_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tr.values = true := by
  decide +kernel
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 1) c753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c753tl c753tr (by decide +kernel) c753tl_closed c753tr_closed
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 4069475217
noncomputable def c754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cb0cd00cb0c100c0c3003040cd
noncomputable def c754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc3f30f03eccc8f32fcc8c03
noncomputable def c754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c754tl c754tr
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c754t⟩
theorem c754tl_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tl.values = true := by
  decide +kernel
theorem c754tr_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tr.values = true := by
  decide +kernel
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 1) c754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c754tl c754tr (by decide +kernel) c754tl_closed c754tr_closed
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 5349475217
noncomputable def c755tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332c334032c0cb0c100c0c3003040cd
noncomputable def c755tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc3f30c0033ccbf32c0f8c03
noncomputable def c755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c755tl c755tr
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c755t⟩
theorem c755tl_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tl.values = true := by
  decide +kernel
theorem c755tr_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tr.values = true := by
  decide +kernel
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 1) c755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c755tl c755tr (by decide +kernel) c755tl_closed c755tr_closed
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 7909475217
noncomputable def c756tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0ccc0f30fcc3c3000c303030c0330
noncomputable def c756tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdc334ccdf337cc103070c133040cd
noncomputable def c756tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15600) c756tll c756tlr
noncomputable def c756trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333efccb03e0cfb3323f37fcd0cc8f32
noncomputable def c756trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf0c3f30f033c00ffcf8cc3f30f00f
noncomputable def c756tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c756trl c756trr
noncomputable def c756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c756tl c756tr
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c756t⟩
theorem c756tll_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tll.values = true := by
  decide +kernel
theorem c756tlr_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tlr.values = true := by
  decide +kernel
theorem c756tl_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15600) c756tll c756tlr (by decide +kernel) c756tll_closed c756tlr_closed
theorem c756trl_closed : every (GhostNGram.checkLocal c756M c756S 1) c756trl.values = true := by
  decide +kernel
theorem c756trr_closed : every (GhostNGram.checkLocal c756M c756S 1) c756trr.values = true := by
  decide +kernel
theorem c756tr_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c756trl c756trr (by decide +kernel) c756trl_closed c756trr_closed
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c756tl c756tr (by decide +kernel) c756tl_closed c756tr_closed
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 9189475217
noncomputable def c757tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230c80cdc334032c0040c100c0c3000070c1
noncomputable def c757tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc03330fcc3fccb03e0ccb3323cc8c03
noncomputable def c757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c757tl c757tr
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c757t⟩
theorem c757tl_closed : every (GhostNGram.checkLocal c757M c757S 1) c757tl.values = true := by
  decide +kernel
theorem c757tr_closed : every (GhostNGram.checkLocal c757M c757S 1) c757tr.values = true := by
  decide +kernel
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c757tl c757tr (by decide +kernel) c757tl_closed c757tr_closed
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 10469475217
noncomputable def c758tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cb0cd00cb0c100c0c3003040cd
noncomputable def c758tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc3f30f03eccc8f32fcc8c03
noncomputable def c758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c758tl c758tr
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c758t⟩
theorem c758tl_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tl.values = true := by
  decide +kernel
theorem c758tr_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tr.values = true := by
  decide +kernel
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c758tl c758tr (by decide +kernel) c758tl_closed c758tr_closed
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 11749475217
noncomputable def c759tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332c334032c0cb0c100c0c3003040cd
noncomputable def c759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300ccc3f30c0033ccbf32c0fb003
noncomputable def c759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c759tl c759tr
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c759t⟩
theorem c759tl_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tl.values = true := by
  decide +kernel
theorem c759tr_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tr.values = true := by
  decide +kernel
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 1) c759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c759tl c759tr (by decide +kernel) c759tl_closed c759tr_closed
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 14309475217
noncomputable def c760t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30c03fc0f8f32fcc8cc30cc80cdc3340c100c0c30c307332
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c760t⟩
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  decide +kernel
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 15589475217
noncomputable def c761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccc3f30c03e3ccbf32c0f833203370cd030403030c0c01c307332
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c761t⟩
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 1) c761t.values = true := by
  decide +kernel
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 16869475217
noncomputable def c762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332c33703230cb0c100c0c3003040cd
noncomputable def c762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccc3f30cc033ccbf32c0fbc03
noncomputable def c762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c762tl c762tr
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c762t⟩
theorem c762tl_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tl.values = true := by
  decide +kernel
theorem c762tr_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tr.values = true := by
  decide +kernel
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 1) c762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c762tl c762tr (by decide +kernel) c762tl_closed c762tr_closed
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 18149475217
noncomputable def c763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccc3f30f03e3ccbf32300c332c337032c30403030c00c10337332
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c763t⟩
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  decide +kernel
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 21989475217
noncomputable def c764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30c03fc0f8f32fcc8cc30cc80cdc3340c100c0c30c307332
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c764t⟩
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 1) c764t.values = true := by
  decide +kernel
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 24549475217
noncomputable def c765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccb0cd0ccb0c100c0c3003040cd
noncomputable def c765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccc3f30c0c3fcc803ec0fb0c3
noncomputable def c765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c765tl c765tr
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c765t⟩
theorem c765tl_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tl.values = true := by
  decide +kernel
theorem c765tr_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tr.values = true := by
  decide +kernel
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c765tl c765tr (by decide +kernel) c765tl_closed c765tr_closed
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 229491217
noncomputable def c766tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3073cf0ccfc33ff00ccc03f30000c3303000cc330f0
noncomputable def c766tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf30cc33e33cf830c333f340332303340ccd30f34c03e
noncomputable def c766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c766tl c766tr
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c766t⟩
theorem c766tl_closed : every (GhostNGram.checkLocal c766M c766S 2) c766tl.values = true := by
  decide +kernel
theorem c766tr_closed : every (GhostNGram.checkLocal c766M c766S 2) c766tr.values = true := by
  decide +kernel
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 2) c766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c766tl c766tr (by decide +kernel) c766tl_closed c766tr_closed
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 1509499217
noncomputable def c767tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x1dd51c5b16e8000151c5b66e0000156c5b66e001dd5000716e83ba6a00e2d8d83ba6a8b62d8d8000000000018001dc9000001803ba6a000038d800015000766e0
noncomputable def c767tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x71c5b6c3901dd31c5b1d2901dd36c5b1d290000700076c39000ee00003b250000000003201000001d9b6201000006d9b620101dd300071d29
noncomputable def c767tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32802483148520) c767tll c767tlr
noncomputable def c767trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x8b6d8a9e00000b36c4382000ee0000048e0000000ed8a9e000008b6cdb55000ee00e2db55000ee8b62db550000000ecdb550000000064382
noncomputable def c767trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x1dd36c5b6537000076d9b671301dd30007653701dd31c5b65370000700003713000ee8b63aace000ee00ecd9da000ee8b6cd9da000071d9b6713
noncomputable def c767tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1022217136846) c767trl c767trr
noncomputable def c767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 31882701881) c767tl c767tr
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 4 5 0x6d9b61d9b66c5b61c5b6000766c5b11c5b1000718b6cd00ecd8b62d00e2d0000300000), (unpackWindows 4 4 5 0x1dd3000ee0000700000), c767t⟩
theorem c767tll_closed : every (GhostNGram.checkLocal c767M c767S 3) c767tll.values = true := by
  decide +kernel
theorem c767tlr_closed : every (GhostNGram.checkLocal c767M c767S 3) c767tlr.values = true := by
  decide +kernel
theorem c767tl_closed : every (GhostNGram.checkLocal c767M c767S 3) c767tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32802483148520) c767tll c767tlr (by decide +kernel) c767tll_closed c767tlr_closed
theorem c767trl_closed : every (GhostNGram.checkLocal c767M c767S 3) c767trl.values = true := by
  decide +kernel
theorem c767trr_closed : every (GhostNGram.checkLocal c767M c767S 3) c767trr.values = true := by
  decide +kernel
theorem c767tr_closed : every (GhostNGram.checkLocal c767M c767S 3) c767tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1022217136846) c767trl c767trr (by decide +kernel) c767trl_closed c767trr_closed
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 3) c767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 31882701881) c767tl c767tr (by decide +kernel) c767tl_closed c767tr_closed
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 2789499217
noncomputable def c768tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xedc534e5d3eb714d3901dc000f09400051b8201000186e08067d70003c2574ee01e1ba1d3bb7146e8002e01e1ba3ae4800018000000000600ee48000180002edc51ba00000003201
noncomputable def c768tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xee98f0dc5deba63c37177ae9e28dc5d00018a37174ee9e28dc5d00003c371767d761b8a4d74d546e21467d751b8a4d74fa01e34e407751b8a4d01dd86e2935d3561b8851
noncomputable def c768tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 940019001) c768tll c768tlr
noncomputable def c768trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1dc3c3678a7d70f0d9e201dd8a36788ee9b710eaaeba6dc43aaa7d7628d9e23ba601c3aa8000629ab9e00003c6ae78077000048e00000190e0800037043829f5c000123bae98070eaa
noncomputable def c768trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1d3ed1b874374fb86e1d0fae98078537eba6dc514dcee9807853774fa000dd0c003d1b8713000f86e1c4fae98f1abf6eba78a6afd8ee98f1abf6000e000dc4cee9b714537
noncomputable def c768tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1024855747574) c768trl c768trr
noncomputable def c768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2007091918945) c768tl c768tr
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xc37146e003c37141e1b8a340018000), (unpackWindows 7 3 5 0xe9f7ae99dd39f5c03b80038000), c768t⟩
theorem c768tll_closed : every (GhostNGram.checkLocal c768M c768S 2) c768tll.values = true := by
  decide +kernel
theorem c768tlr_closed : every (GhostNGram.checkLocal c768M c768S 2) c768tlr.values = true := by
  decide +kernel
theorem c768tl_closed : every (GhostNGram.checkLocal c768M c768S 2) c768tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 940019001) c768tll c768tlr (by decide +kernel) c768tll_closed c768tlr_closed
theorem c768trl_closed : every (GhostNGram.checkLocal c768M c768S 2) c768trl.values = true := by
  decide +kernel
theorem c768trr_closed : every (GhostNGram.checkLocal c768M c768S 2) c768trr.values = true := by
  decide +kernel
theorem c768tr_closed : every (GhostNGram.checkLocal c768M c768S 2) c768tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1024855747574) c768trl c768trr (by decide +kernel) c768trl_closed c768trr_closed
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 2) c768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2007091918945) c768tl c768tr (by decide +kernel) c768tl_closed c768tr_closed
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 4069499217
noncomputable def c769tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1874000038264d80000e080038076c4100003b3ed5507400003820000000c80400059f620100000000600f058000180002a01d9f800780003b2d
noncomputable def c769tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3d9f68133c2601d98fe6c380004039b26000183c003800381384d8000e7680780ecf9da0000fb10e08078000058e00003b62a78e838000403
noncomputable def c769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c769tl c769tr
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x59f600ec3b3c0018000), (unpackWindows 11 3 5 0x784e6c980f084d8c9b187420e89b0e741c0038000), c769t⟩
theorem c769tl_closed : every (GhostNGram.checkLocal c769M c769S 2) c769tl.values = true := by
  decide +kernel
theorem c769tr_closed : every (GhostNGram.checkLocal c769M c769S 2) c769tr.values = true := by
  decide +kernel
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 2) c769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c769tl c769tr (by decide +kernel) c769tl_closed c769tr_closed
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 5349499217
noncomputable def c770tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3f043829b100000e08000006438200003c3f1740038078d4184d801e3545074000038201e0000f0b40000003201000187e0805945800018000000000600f058000180002e01e1fa26ca0003c2d
noncomputable def c770tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x213e807886b3c2601e18fe1360003a63000e000e04e1360000403ec26000183c003e1f88133a0e000100e7d800039e201e03c3e788f098f1aeb29b2800016380000f1ab9eec263c6bac98838000403
noncomputable def c770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32212256142) c770tl c770tr
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x61f800f03c3c0018000), (unpackWindows 13 3 5 0x427d9b29d84cf09cfb001e109b26c420e8620e741c0038000), c770t⟩
theorem c770tl_closed : every (GhostNGram.checkLocal c770M c770S 2) c770tl.values = true := by
  decide +kernel
theorem c770tr_closed : every (GhostNGram.checkLocal c770M c770S 2) c770tr.values = true := by
  decide +kernel
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 2) c770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32212256142) c770tl c770tr (by decide +kernel) c770tl_closed c770tr_closed
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 9189499217
noncomputable def c771tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f0cffc330f00fcc33f30cf3c33c300ccc33030000c030300f0c33330
noncomputable def c771tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303340ccd30c34cf0d0033400c13003433010f00403010fc04cc0d
noncomputable def c771tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12289) c771tll c771tlr
noncomputable def c771trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc3e30cf8c03e33fc8003e030f8c0f2333c80c3230f34cfcd00cc8c3f2
noncomputable def c771trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf3f3fcfcfc3f30cfcf33f300fcf03c30c30cc0c3f030f30f330f
noncomputable def c771tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53054) c771trl c771trr
noncomputable def c771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c771tl c771tr
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c771t⟩
theorem c771tll_closed : every (GhostNGram.checkLocal c771M c771S 2) c771tll.values = true := by
  decide +kernel
theorem c771tlr_closed : every (GhostNGram.checkLocal c771M c771S 2) c771tlr.values = true := by
  decide +kernel
theorem c771tl_closed : every (GhostNGram.checkLocal c771M c771S 2) c771tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12289) c771tll c771tlr (by decide +kernel) c771tll_closed c771tlr_closed
theorem c771trl_closed : every (GhostNGram.checkLocal c771M c771S 2) c771trl.values = true := by
  decide +kernel
theorem c771trr_closed : every (GhostNGram.checkLocal c771M c771S 2) c771trr.values = true := by
  decide +kernel
theorem c771tr_closed : every (GhostNGram.checkLocal c771M c771S 2) c771tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53054) c771trl c771trr (by decide +kernel) c771trl_closed c771trr_closed
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 2) c771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c771tl c771tr (by decide +kernel) c771tl_closed c771tr_closed
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 10469499217
noncomputable def c772tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffc330f0cf3c333f0cccc03f30000c330300ccc33f30
noncomputable def c772tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3233334c3cd33f34c0cd0cc043f01003040ccd
noncomputable def c772tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 769) c772tll c772tlr
noncomputable def c772trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0ccc3e30cf8cf3e33fc8c03e303c8ccf230fc80c3e
noncomputable def c772trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcfcc33f3ccfccf3f330f0c30c3cc3cc03f3f0f
noncomputable def c772tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16131) c772trl c772trr
noncomputable def c772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c772tl c772tr
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c772t⟩
theorem c772tll_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tll.values = true := by
  decide +kernel
theorem c772tlr_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tlr.values = true := by
  decide +kernel
theorem c772tl_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 769) c772tll c772tlr (by decide +kernel) c772tll_closed c772tlr_closed
theorem c772trl_closed : every (GhostNGram.checkLocal c772M c772S 2) c772trl.values = true := by
  decide +kernel
theorem c772trr_closed : every (GhostNGram.checkLocal c772M c772S 2) c772trr.values = true := by
  decide +kernel
theorem c772tr_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16131) c772trl c772trr (by decide +kernel) c772trl_closed c772trr_closed
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 2) c772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c772tl c772tr (by decide +kernel) c772tl_closed c772tr_closed
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 11749499217
noncomputable def c773tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x71f70000c7d6801d000000b0e00000361a54780000003107028072000001c09c7e00000070200000f6041c0800000d83d85500740000360b4000700361a4100000000310040000000003001d02c00000c00001500360f680000183d8100481c800000702
noncomputable def c773tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1f71f00c59c8300740360c593c771f00c59c830001d8316710c771f003620331d04c00d830fdc7e00003164f0001d83d8404df81300000c0f0001c0003404c72070000080371f8000034d8801d00d83d3627e01c0000200df71f00002033
noncomputable def c773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2044631129946) c773tl c773tr
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x183d800360360f0d830000c0000c0000), (unpackWindows 12 3 6 0x71f81f71f1dc7dc7dc0077001d08072081c87e01c72070001c0000), c773t⟩
theorem c773tl_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tl.values = true := by
  decide +kernel
theorem c773tr_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tr.values = true := by
  decide +kernel
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 2) c773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2044631129946) c773tl c773tr (by decide +kernel) c773tl_closed c773tr_closed
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 14309499217
noncomputable def c774tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x38078d393ba71e478b4003c794d3901dc000f09400051b8201000186e0804ee98071e2d002e01e1ba1d3580038e0002f1e51ba1d358e3c8d000000000600ee4800018074d7c8f23400000003201
noncomputable def c774tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xee980785b7000f86e1c4cee9c7945b7000e000dc4c077728d9e201dc3c36788003d1b87130001ca6ae78000370438201dc00012380000f0dc5d01ddc8f2934000728dc5d00000190e080000f1ab9e
noncomputable def c774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31958747725) c774tl c774tr
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xe47838f30dc51b800f11e523c880711e1bca340018000), (unpackWindows 4 3 5 0x3ba603b80038000), c774t⟩
theorem c774tl_closed : every (GhostNGram.checkLocal c774M c774S 2) c774tl.values = true := by
  decide +kernel
theorem c774tr_closed : every (GhostNGram.checkLocal c774M c774S 2) c774tr.values = true := by
  decide +kernel
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 2) c774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31958747725) c774tl c774tr (by decide +kernel) c774tl_closed c774tr_closed
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part138
