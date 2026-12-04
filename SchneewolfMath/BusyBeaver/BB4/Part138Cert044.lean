import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def c4752M : Machine 4 := unpackMachine4 17672643297
noncomputable def c4752tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c0040c1c3073cc00c0ccc0f30fcc
noncomputable def c4752tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff3cf03f03ffc33ccc8f323038cf3
noncomputable def c4752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4752tl c4752tr
noncomputable def c4752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4752t⟩
theorem c4752tl_closed : every (GhostNGram.checkLocal c4752M c4752S 1) c4752tl.values = true := by
  decide +kernel
theorem c4752tr_closed : every (GhostNGram.checkLocal c4752M c4752S 1) c4752tr.values = true := by
  decide +kernel
theorem c4752t_closed : every (GhostNGram.checkLocal c4752M c4752S 1) c4752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4752tl c4752tr (by decide +kernel) c4752tl_closed c4752tr_closed
noncomputable def c4752 : VerifiedNonhalting4 := ⟨c4752M,
  GhostNGram.check_neverHalts c4752M c4752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4752t_closed)⟩
noncomputable def c4753M : Machine 4 := unpackMachine4 17685443297
noncomputable def c4753tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3320f300c10f0400c00c00f00fc030c
noncomputable def c4753tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0fccff303fc0f33338fce00cccf3
noncomputable def c4753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c4753tl c4753tr
noncomputable def c4753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c4753t⟩
theorem c4753tl_closed : every (GhostNGram.checkLocal c4753M c4753S 1) c4753tl.values = true := by
  decide +kernel
theorem c4753tr_closed : every (GhostNGram.checkLocal c4753M c4753S 1) c4753tr.values = true := by
  decide +kernel
theorem c4753t_closed : every (GhostNGram.checkLocal c4753M c4753S 1) c4753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c4753tl c4753tr (by decide +kernel) c4753tl_closed c4753tr_closed
noncomputable def c4753 : VerifiedNonhalting4 := ⟨c4753M,
  GhostNGram.check_neverHalts c4753M c4753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4753t_closed)⟩
noncomputable def c4754M : Machine 4 := unpackMachine4 17704643297
noncomputable def c4754t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e33cc0c100c03ccf004332
noncomputable def c4754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4754t⟩
theorem c4754t_closed : every (GhostNGram.checkLocal c4754M c4754S 1) c4754t.values = true := by
  decide +kernel
noncomputable def c4754 : VerifiedNonhalting4 := ⟨c4754M,
  GhostNGram.check_neverHalts c4754M c4754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4754t_closed)⟩
noncomputable def c4755M : Machine 4 := unpackMachine4 1032667437
noncomputable def c4755tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc00073fcf3f03fc3ff00fcc3f0c3c00c3c30f0f0cfc
noncomputable def c4755tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cf00e3ccbf3230cf0320ccbccdc304ccd00cb332
noncomputable def c4755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c4755tl c4755tr
noncomputable def c4755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4755t⟩
theorem c4755tl_closed : every (GhostNGram.checkLocal c4755M c4755S 1) c4755tl.values = true := by
  decide +kernel
theorem c4755tr_closed : every (GhostNGram.checkLocal c4755M c4755S 1) c4755tr.values = true := by
  decide +kernel
theorem c4755t_closed : every (GhostNGram.checkLocal c4755M c4755S 1) c4755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c4755tl c4755tr (by decide +kernel) c4755tl_closed c4755tr_closed
noncomputable def c4755 : VerifiedNonhalting4 := ⟨c4755M,
  GhostNGram.check_neverHalts c4755M c4755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4755t_closed)⟩
noncomputable def c4756M : Machine 4 := unpackMachine4 1035867437
noncomputable def c4756tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff3ffcf3f03fccff00fcc3f0c3c00c3c30f0f0cfc
noncomputable def c4756tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3fccb00e30cc332cccbccdc304ccd00c8f32
noncomputable def c4756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c4756tl c4756tr
noncomputable def c4756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4756t⟩
theorem c4756tl_closed : every (GhostNGram.checkLocal c4756M c4756S 1) c4756tl.values = true := by
  decide +kernel
theorem c4756tr_closed : every (GhostNGram.checkLocal c4756M c4756S 1) c4756tr.values = true := by
  decide +kernel
theorem c4756t_closed : every (GhostNGram.checkLocal c4756M c4756S 1) c4756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c4756tl c4756tr (by decide +kernel) c4756tl_closed c4756tr_closed
noncomputable def c4756 : VerifiedNonhalting4 := ⟨c4756M,
  GhostNGram.check_neverHalts c4756M c4756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4756t_closed)⟩
noncomputable def c4757M : Machine 4 := unpackMachine4 1048667437
noncomputable def c4757tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff0cfcf3f03fcf0f00fc00c3c3030f30fc
noncomputable def c4757tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300d03070c10034c01fff0001c007c01
noncomputable def c4757tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c4757tll c4757tlr
noncomputable def c4757trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333230cbc320cc8032f034ccdf337032
noncomputable def c4757trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333ccc0efcc800ec03bc0e
noncomputable def c4757tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c4757trl c4757trr
noncomputable def c4757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c4757tl c4757tr
noncomputable def c4757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4757t⟩
theorem c4757tll_closed : every (GhostNGram.checkLocal c4757M c4757S 1) c4757tll.values = true := by
  decide +kernel
theorem c4757tlr_closed : every (GhostNGram.checkLocal c4757M c4757S 1) c4757tlr.values = true := by
  decide +kernel
theorem c4757tl_closed : every (GhostNGram.checkLocal c4757M c4757S 1) c4757tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c4757tll c4757tlr (by decide +kernel) c4757tll_closed c4757tlr_closed
theorem c4757trl_closed : every (GhostNGram.checkLocal c4757M c4757S 1) c4757trl.values = true := by
  decide +kernel
theorem c4757trr_closed : every (GhostNGram.checkLocal c4757M c4757S 1) c4757trr.values = true := by
  decide +kernel
theorem c4757tr_closed : every (GhostNGram.checkLocal c4757M c4757S 1) c4757tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c4757trl c4757trr (by decide +kernel) c4757trl_closed c4757trr_closed
theorem c4757t_closed : every (GhostNGram.checkLocal c4757M c4757S 1) c4757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c4757tl c4757tr (by decide +kernel) c4757tl_closed c4757tr_closed
noncomputable def c4757 : VerifiedNonhalting4 := ⟨c4757M,
  GhostNGram.check_neverHalts c4757M c4757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4757t_closed)⟩
noncomputable def c4758M : Machine 4 := unpackMachine4 1055067437
noncomputable def c4758t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ccc33f0cc3323337ccdc0383fc33f3cfcf0f0030f0c0c3c03f00c1
noncomputable def c4758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4758t⟩
theorem c4758t_closed : every (GhostNGram.checkLocal c4758M c4758S 1) c4758t.values = true := by
  decide +kernel
noncomputable def c4758 : VerifiedNonhalting4 := ⟨c4758M,
  GhostNGram.check_neverHalts c4758M c4758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4758t_closed)⟩
noncomputable def c4759M : Machine 4 := unpackMachine4 1064667437
noncomputable def c4759tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0103073fc3ff3ffc33f3cfc00c3c30f0f03fc
noncomputable def c4759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc03ec0f8cf3ccc8f323337ccd0ccbf32
noncomputable def c4759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c4759tl c4759tr
noncomputable def c4759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4759t⟩
theorem c4759tl_closed : every (GhostNGram.checkLocal c4759M c4759S 1) c4759tl.values = true := by
  decide +kernel
theorem c4759tr_closed : every (GhostNGram.checkLocal c4759M c4759S 1) c4759tr.values = true := by
  decide +kernel
theorem c4759t_closed : every (GhostNGram.checkLocal c4759M c4759S 1) c4759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c4759tl c4759tr (by decide +kernel) c4759tl_closed c4759tr_closed
noncomputable def c4759 : VerifiedNonhalting4 := ⟨c4759M,
  GhostNGram.check_neverHalts c4759M c4759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4759t_closed)⟩
noncomputable def c4760M : Machine 4 := unpackMachine4 1067867437
noncomputable def c4760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3073fc3ff3ffc33f3cfc00c3c30f0f03fc
noncomputable def c4760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03ef0cccf3ccc8f32f334c320ccbf32
noncomputable def c4760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4760tl c4760tr
noncomputable def c4760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4760t⟩
theorem c4760tl_closed : every (GhostNGram.checkLocal c4760M c4760S 1) c4760tl.values = true := by
  decide +kernel
theorem c4760tr_closed : every (GhostNGram.checkLocal c4760M c4760S 1) c4760tr.values = true := by
  decide +kernel
theorem c4760t_closed : every (GhostNGram.checkLocal c4760M c4760S 1) c4760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4760tl c4760tr (by decide +kernel) c4760tl_closed c4760tr_closed
noncomputable def c4760 : VerifiedNonhalting4 := ⟨c4760M,
  GhostNGram.check_neverHalts c4760M c4760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4760t_closed)⟩
noncomputable def c4761M : Machine 4 := unpackMachine4 1071067437
noncomputable def c4761tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff3ffcf3f03fccff00fcc3f0c3c00c3c30f0f0cfc
noncomputable def c4761tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cff32c0f8c330ccb332c304ccdf334f32
noncomputable def c4761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c4761tl c4761tr
noncomputable def c4761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4761t⟩
theorem c4761tl_closed : every (GhostNGram.checkLocal c4761M c4761S 1) c4761tl.values = true := by
  decide +kernel
theorem c4761tr_closed : every (GhostNGram.checkLocal c4761M c4761S 1) c4761tr.values = true := by
  decide +kernel
theorem c4761t_closed : every (GhostNGram.checkLocal c4761M c4761S 1) c4761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c4761tl c4761tr (by decide +kernel) c4761tl_closed c4761tr_closed
noncomputable def c4761 : VerifiedNonhalting4 := ⟨c4761M,
  GhostNGram.check_neverHalts c4761M c4761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4761t_closed)⟩
noncomputable def c4762M : Machine 4 := unpackMachine4 1087067437
noncomputable def c4762t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3c0f8cf3f3340c133343323ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c4762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4762t⟩
theorem c4762t_closed : every (GhostNGram.checkLocal c4762M c4762S 1) c4762t.values = true := by
  decide +kernel
noncomputable def c4762 : VerifiedNonhalting4 := ⟨c4762M,
  GhostNGram.check_neverHalts c4762M c4762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4762t_closed)⟩
noncomputable def c4763M : Machine 4 := unpackMachine4 2306275437
noncomputable def c4763tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3073fc3ff3ffc33f3cfc00c3c30f0f03fc
noncomputable def c4763tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ffcc8cf3f3cf3323337ccd0cc8f32
noncomputable def c4763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c4763tl c4763tr
noncomputable def c4763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4763t⟩
theorem c4763tl_closed : every (GhostNGram.checkLocal c4763M c4763S 1) c4763tl.values = true := by
  decide +kernel
theorem c4763tr_closed : every (GhostNGram.checkLocal c4763M c4763S 1) c4763tr.values = true := by
  decide +kernel
theorem c4763t_closed : every (GhostNGram.checkLocal c4763M c4763S 1) c4763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c4763tl c4763tr (by decide +kernel) c4763tl_closed c4763tr_closed
noncomputable def c4763 : VerifiedNonhalting4 := ⟨c4763M,
  GhostNGram.check_neverHalts c4763M c4763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4763t_closed)⟩
noncomputable def c4764M : Machine 4 := unpackMachine4 3586275437
noncomputable def c4764tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc00073fcf3f03fc3ff00fcc3f0c3c00c3c30f0f0cfc
noncomputable def c4764tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3c03cc333ccbf3233cf0320ccbccdc304ccd00cb332
noncomputable def c4764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c4764tl c4764tr
noncomputable def c4764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4764t⟩
theorem c4764tl_closed : every (GhostNGram.checkLocal c4764M c4764S 1) c4764tl.values = true := by
  decide +kernel
theorem c4764tr_closed : every (GhostNGram.checkLocal c4764M c4764S 1) c4764tr.values = true := by
  decide +kernel
theorem c4764t_closed : every (GhostNGram.checkLocal c4764M c4764S 1) c4764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c4764tl c4764tr (by decide +kernel) c4764tl_closed c4764tr_closed
noncomputable def c4764 : VerifiedNonhalting4 := ⟨c4764M,
  GhostNGram.check_neverHalts c4764M c4764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4764t_closed)⟩
noncomputable def c4765M : Machine 4 := unpackMachine4 4866275437
noncomputable def c4765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff3ffcf3f03fccff00fcc3f0c3c00c3c30f0f0cfc
noncomputable def c4765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cf00ffcc8c3333cc332cccbccdc304ccd00c8f32
noncomputable def c4765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c4765tl c4765tr
noncomputable def c4765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4765t⟩
theorem c4765tl_closed : every (GhostNGram.checkLocal c4765M c4765S 1) c4765tl.values = true := by
  decide +kernel
theorem c4765tr_closed : every (GhostNGram.checkLocal c4765M c4765S 1) c4765tr.values = true := by
  decide +kernel
theorem c4765t_closed : every (GhostNGram.checkLocal c4765M c4765S 1) c4765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c4765tl c4765tr (by decide +kernel) c4765tl_closed c4765tr_closed
noncomputable def c4765 : VerifiedNonhalting4 := ⟨c4765M,
  GhostNGram.check_neverHalts c4765M c4765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4765t_closed)⟩
noncomputable def c4766M : Machine 4 := unpackMachine4 8706275437
noncomputable def c4766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f00f0cc8ccdf334cf30304cfc0ff3c3000c0c30f0f00cd
noncomputable def c4766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4766t⟩
theorem c4766t_closed : every (GhostNGram.checkLocal c4766M c4766S 1) c4766t.values = true := by
  decide +kernel
noncomputable def c4766 : VerifiedNonhalting4 := ⟨c4766M,
  GhostNGram.check_neverHalts c4766M c4766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4766t_closed)⟩
noncomputable def c4767M : Machine 4 := unpackMachine4 12546275437
noncomputable def c4767t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fc3333cc3323337ccd30cc3fc33f3cfcf0f0030f0c0c3c03f00c1
noncomputable def c4767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4767t⟩
theorem c4767t_closed : every (GhostNGram.checkLocal c4767M c4767S 1) c4767t.values = true := by
  decide +kernel
noncomputable def c4767 : VerifiedNonhalting4 := ⟨c4767M,
  GhostNGram.check_neverHalts c4767M c4767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4767t_closed)⟩
noncomputable def c4768M : Machine 4 := unpackMachine4 17666275437
noncomputable def c4768tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3073fc3ff3ffc33f3cfc00c3c30f0f03fc
noncomputable def c4768tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ffc3333cfcf3ccc8f32f334c320ccbf32
noncomputable def c4768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4768tl c4768tr
noncomputable def c4768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4768t⟩
theorem c4768tl_closed : every (GhostNGram.checkLocal c4768M c4768S 1) c4768tl.values = true := by
  decide +kernel
theorem c4768tr_closed : every (GhostNGram.checkLocal c4768M c4768S 1) c4768tr.values = true := by
  decide +kernel
theorem c4768t_closed : every (GhostNGram.checkLocal c4768M c4768S 1) c4768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4768tl c4768tr (by decide +kernel) c4768tl_closed c4768tr_closed
noncomputable def c4768 : VerifiedNonhalting4 := ⟨c4768M,
  GhostNGram.check_neverHalts c4768M c4768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4768t_closed)⟩
noncomputable def c4769M : Machine 4 := unpackMachine4 21506275437
noncomputable def c4769tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff00c10ff0cfcf3f0ffcffc03f03fc0cf000c3c30f3c3c3c
noncomputable def c4769tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ff3fcf03fc3fffcd0cc83cd3337ccd3f34cf3
noncomputable def c4769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c4769tl c4769tr
noncomputable def c4769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4769t⟩
theorem c4769tl_closed : every (GhostNGram.checkLocal c4769M c4769S 1) c4769tl.values = true := by
  decide +kernel
theorem c4769tr_closed : every (GhostNGram.checkLocal c4769M c4769S 1) c4769tr.values = true := by
  decide +kernel
theorem c4769t_closed : every (GhostNGram.checkLocal c4769M c4769S 1) c4769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c4769tl c4769tr (by decide +kernel) c4769tl_closed c4769tr_closed
noncomputable def c4769 : VerifiedNonhalting4 := ⟨c4769M,
  GhostNGram.check_neverHalts c4769M c4769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4769t_closed)⟩
noncomputable def c4770M : Machine 4 := unpackMachine4 25346275437
noncomputable def c4770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f33cfcf3f3340c133343323ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c4770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4770t⟩
theorem c4770t_closed : every (GhostNGram.checkLocal c4770M c4770S 1) c4770t.values = true := by
  decide +kernel
noncomputable def c4770 : VerifiedNonhalting4 := ⟨c4770M,
  GhostNGram.check_neverHalts c4770M c4770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4770t_closed)⟩
noncomputable def c4771M : Machine 4 := unpackMachine4 1026291437
noncomputable def c4771tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3c33f033cffc3c3c3cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c4771tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff33f37fcd0cc8ccdf337ffc0ff0ffc03043cd
noncomputable def c4771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c4771tl c4771tr
noncomputable def c4771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4771t⟩
theorem c4771tl_closed : every (GhostNGram.checkLocal c4771M c4771S 1) c4771tl.values = true := by
  decide +kernel
theorem c4771tr_closed : every (GhostNGram.checkLocal c4771M c4771S 1) c4771tr.values = true := by
  decide +kernel
theorem c4771t_closed : every (GhostNGram.checkLocal c4771M c4771S 1) c4771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c4771tl c4771tr (by decide +kernel) c4771tl_closed c4771tr_closed
noncomputable def c4771 : VerifiedNonhalting4 := ⟨c4771M,
  GhostNGram.check_neverHalts c4771M c4771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4771t_closed)⟩
noncomputable def c4772M : Machine 4 := unpackMachine4 1026299437
noncomputable def c4772tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x4ffcfff3cfc03f0cfc0ff0f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c4772tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fccf3333cc332ff3403230cfccdfc34ccd0c3400d3037c0d3c34fcd
noncomputable def c4772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c4772tl c4772tr
noncomputable def c4772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4772t⟩
theorem c4772tl_closed : every (GhostNGram.checkLocal c4772M c4772S 1) c4772tl.values = true := by
  decide +kernel
theorem c4772tr_closed : every (GhostNGram.checkLocal c4772M c4772S 1) c4772tr.values = true := by
  decide +kernel
theorem c4772t_closed : every (GhostNGram.checkLocal c4772M c4772S 1) c4772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c4772tl c4772tr (by decide +kernel) c4772tl_closed c4772tr_closed
noncomputable def c4772 : VerifiedNonhalting4 := ⟨c4772M,
  GhostNGram.check_neverHalts c4772M c4772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4772t_closed)⟩
noncomputable def c4773M : Machine 4 := unpackMachine4 3586315437
noncomputable def c4773tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc304ffcfff00c133f3cfc00c3c30f0f03fc
noncomputable def c4773tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff3cc30f3c3ff32f3343323cc8cf3
noncomputable def c4773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4773tl c4773tr
noncomputable def c4773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4773t⟩
theorem c4773tl_closed : every (GhostNGram.checkLocal c4773M c4773S 1) c4773tl.values = true := by
  decide +kernel
theorem c4773tr_closed : every (GhostNGram.checkLocal c4773M c4773S 1) c4773tr.values = true := by
  decide +kernel
theorem c4773t_closed : every (GhostNGram.checkLocal c4773M c4773S 1) c4773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4773tl c4773tr (by decide +kernel) c4773tl_closed c4773tr_closed
noncomputable def c4773 : VerifiedNonhalting4 := ⟨c4773M,
  GhostNGram.check_neverHalts c4773M c4773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4773t_closed)⟩
noncomputable def c4774M : Machine 4 := unpackMachine4 4866315437
noncomputable def c4774tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccd03070c13ff03fccff3ffc33f00fcc3f0c3c00c3c30f0f3cfc
noncomputable def c4774tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0f303ccf3f3cc30fc3cbf3203cb332c0c83323cc8c33
noncomputable def c4774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c4774tl c4774tr
noncomputable def c4774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4774t⟩
theorem c4774tl_closed : every (GhostNGram.checkLocal c4774M c4774S 1) c4774tl.values = true := by
  decide +kernel
theorem c4774tr_closed : every (GhostNGram.checkLocal c4774M c4774S 1) c4774tr.values = true := by
  decide +kernel
theorem c4774t_closed : every (GhostNGram.checkLocal c4774M c4774S 1) c4774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c4774tl c4774tr (by decide +kernel) c4774tl_closed c4774tr_closed
noncomputable def c4774 : VerifiedNonhalting4 := ⟨c4774M,
  GhostNGram.check_neverHalts c4774M c4774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4774t_closed)⟩
noncomputable def c4775M : Machine 4 := unpackMachine4 6146315437
noncomputable def c4775tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x304ffcfff3cfcfcf0cfc0ff3ff00fc0ff003c0030f0c3f30f3c3c3c
noncomputable def c4775tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3f3f333cc3f33fcc0f30cc83333f34ccdf3343cdff370f3
noncomputable def c4775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c4775tl c4775tr
noncomputable def c4775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4775t⟩
theorem c4775tl_closed : every (GhostNGram.checkLocal c4775M c4775S 1) c4775tl.values = true := by
  decide +kernel
theorem c4775tr_closed : every (GhostNGram.checkLocal c4775M c4775S 1) c4775tr.values = true := by
  decide +kernel
theorem c4775t_closed : every (GhostNGram.checkLocal c4775M c4775S 1) c4775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c4775tl c4775tr (by decide +kernel) c4775tl_closed c4775tr_closed
noncomputable def c4775 : VerifiedNonhalting4 := ⟨c4775M,
  GhostNGram.check_neverHalts c4775M c4775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4775t_closed)⟩
noncomputable def c4776M : Machine 4 := unpackMachine4 8706315437
noncomputable def c4776tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc33f3cfcf0f003c30f3f3cf3c3f3003c3c3000c0c303cc3ff0
noncomputable def c4776tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0f33cc3320cccff33f34ccdf3343c1fff00c10337fcd
noncomputable def c4776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c4776tl c4776tr
noncomputable def c4776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4776t⟩
theorem c4776tl_closed : every (GhostNGram.checkLocal c4776M c4776S 1) c4776tl.values = true := by
  decide +kernel
theorem c4776tr_closed : every (GhostNGram.checkLocal c4776M c4776S 1) c4776tr.values = true := by
  decide +kernel
theorem c4776t_closed : every (GhostNGram.checkLocal c4776M c4776S 1) c4776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c4776tl c4776tr (by decide +kernel) c4776tl_closed c4776tr_closed
noncomputable def c4776 : VerifiedNonhalting4 := ⟨c4776M,
  GhostNGram.check_neverHalts c4776M c4776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4776t_closed)⟩
noncomputable def c4777M : Machine 4 := unpackMachine4 9986315437
noncomputable def c4777tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f00f000c3c30fcc3cf0
noncomputable def c4777tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1fff000103043fc03f0cfcf3f0ffc
noncomputable def c4777tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c4777tll c4777tlr
noncomputable def c4777trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff340320ccbccd3037c0d3334fcd
noncomputable def c4777trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3c00f3ccccf33fccc0f
noncomputable def c4777tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c4777trl c4777trr
noncomputable def c4777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c4777tl c4777tr
noncomputable def c4777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4777t⟩
theorem c4777tll_closed : every (GhostNGram.checkLocal c4777M c4777S 1) c4777tll.values = true := by
  decide +kernel
theorem c4777tlr_closed : every (GhostNGram.checkLocal c4777M c4777S 1) c4777tlr.values = true := by
  decide +kernel
theorem c4777tl_closed : every (GhostNGram.checkLocal c4777M c4777S 1) c4777tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c4777tll c4777tlr (by decide +kernel) c4777tll_closed c4777tlr_closed
theorem c4777trl_closed : every (GhostNGram.checkLocal c4777M c4777S 1) c4777trl.values = true := by
  decide +kernel
theorem c4777trr_closed : every (GhostNGram.checkLocal c4777M c4777S 1) c4777trr.values = true := by
  decide +kernel
theorem c4777tr_closed : every (GhostNGram.checkLocal c4777M c4777S 1) c4777tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c4777trl c4777trr (by decide +kernel) c4777trl_closed c4777trr_closed
theorem c4777t_closed : every (GhostNGram.checkLocal c4777M c4777S 1) c4777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c4777tl c4777tr (by decide +kernel) c4777tl_closed c4777tr_closed
noncomputable def c4777 : VerifiedNonhalting4 := ⟨c4777M,
  GhostNGram.check_neverHalts c4777M c4777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4777t_closed)⟩
noncomputable def c4778M : Machine 4 := unpackMachine4 12546315437
noncomputable def c4778tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff00c10ff0cfcf3f0ffcf0f3cf0ffc3f3000c3c3003c3f3c
noncomputable def c4778tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0ff03c00f303c30f33cc33200ccfcd3337ccdff34ff3
noncomputable def c4778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c4778tl c4778tr
noncomputable def c4778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4778t⟩
theorem c4778tl_closed : every (GhostNGram.checkLocal c4778M c4778S 1) c4778tl.values = true := by
  decide +kernel
theorem c4778tr_closed : every (GhostNGram.checkLocal c4778M c4778S 1) c4778tr.values = true := by
  decide +kernel
theorem c4778t_closed : every (GhostNGram.checkLocal c4778M c4778S 1) c4778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c4778tl c4778tr (by decide +kernel) c4778tl_closed c4778tr_closed
noncomputable def c4778 : VerifiedNonhalting4 := ⟨c4778M,
  GhostNGram.check_neverHalts c4778M c4778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4778t_closed)⟩
noncomputable def c4779M : Machine 4 := unpackMachine4 15106315437
noncomputable def c4779tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff0ffc33f3c3cfcf3cfc3fc0cf0f3c3f3000c3c3003c3ff0
noncomputable def c4779tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f3fcc33333cc33fff343cd3f34ccd03043c1f334332
noncomputable def c4779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c4779tl c4779tr
noncomputable def c4779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4779t⟩
theorem c4779tl_closed : every (GhostNGram.checkLocal c4779M c4779S 1) c4779tl.values = true := by
  decide +kernel
theorem c4779tr_closed : every (GhostNGram.checkLocal c4779M c4779S 1) c4779tr.values = true := by
  decide +kernel
theorem c4779t_closed : every (GhostNGram.checkLocal c4779M c4779S 1) c4779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c4779tl c4779tr (by decide +kernel) c4779tl_closed c4779tr_closed
noncomputable def c4779 : VerifiedNonhalting4 := ⟨c4779M,
  GhostNGram.check_neverHalts c4779M c4779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4779t_closed)⟩
noncomputable def c4780M : Machine 4 := unpackMachine4 17666315437
noncomputable def c4780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd0ff00c13334cfc00c3c30f0f3cfc
noncomputable def c4780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffc330cc8cf2f3c8cf3
noncomputable def c4780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4780tl c4780tr
noncomputable def c4780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4780t⟩
theorem c4780tl_closed : every (GhostNGram.checkLocal c4780M c4780S 1) c4780tl.values = true := by
  decide +kernel
theorem c4780tr_closed : every (GhostNGram.checkLocal c4780M c4780S 1) c4780tr.values = true := by
  decide +kernel
theorem c4780t_closed : every (GhostNGram.checkLocal c4780M c4780S 1) c4780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4780tl c4780tr (by decide +kernel) c4780tl_closed c4780tr_closed
noncomputable def c4780 : VerifiedNonhalting4 := ⟨c4780M,
  GhostNGram.check_neverHalts c4780M c4780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4780t_closed)⟩
noncomputable def c4781M : Machine 4 := unpackMachine4 18946315437
noncomputable def c4781tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c3c30f0f3cfc
noncomputable def c4781tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccf33337ccd0ccbcf3
noncomputable def c4781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c4781tl c4781tr
noncomputable def c4781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4781t⟩
theorem c4781tl_closed : every (GhostNGram.checkLocal c4781M c4781S 1) c4781tl.values = true := by
  decide +kernel
theorem c4781tr_closed : every (GhostNGram.checkLocal c4781M c4781S 1) c4781tr.values = true := by
  decide +kernel
theorem c4781t_closed : every (GhostNGram.checkLocal c4781M c4781S 1) c4781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c4781tl c4781tr (by decide +kernel) c4781tl_closed c4781tr_closed
noncomputable def c4781 : VerifiedNonhalting4 := ⟨c4781M,
  GhostNGram.check_neverHalts c4781M c4781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4781t_closed)⟩
noncomputable def c4782M : Machine 4 := unpackMachine4 21506315437
noncomputable def c4782tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f03fc03f0f3cfcf0cfc30f3cf0ffc3f3000c3c3003c3c3c
noncomputable def c4782tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfcff30cc8cf30cffccd3f343c1fff00c13337fcd
noncomputable def c4782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c4782tl c4782tr
noncomputable def c4782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4782t⟩
theorem c4782tl_closed : every (GhostNGram.checkLocal c4782M c4782S 1) c4782tl.values = true := by
  decide +kernel
theorem c4782tr_closed : every (GhostNGram.checkLocal c4782M c4782S 1) c4782tr.values = true := by
  decide +kernel
theorem c4782t_closed : every (GhostNGram.checkLocal c4782M c4782S 1) c4782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c4782tl c4782tr (by decide +kernel) c4782tl_closed c4782tr_closed
noncomputable def c4782 : VerifiedNonhalting4 := ⟨c4782M,
  GhostNGram.check_neverHalts c4782M c4782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4782t_closed)⟩
noncomputable def c4783M : Machine 4 := unpackMachine4 22786315437
noncomputable def c4783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffcfff3cfcfcf0cfc0ff3cf0ffc3f3000c3c3003c3c3c
noncomputable def c4783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfcff30ccccf30cfcfcdff34ccd0f040cdf334332
noncomputable def c4783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c4783tl c4783tr
noncomputable def c4783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4783t⟩
theorem c4783tl_closed : every (GhostNGram.checkLocal c4783M c4783S 1) c4783tl.values = true := by
  decide +kernel
theorem c4783tr_closed : every (GhostNGram.checkLocal c4783M c4783S 1) c4783tr.values = true := by
  decide +kernel
theorem c4783t_closed : every (GhostNGram.checkLocal c4783M c4783S 1) c4783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c4783tl c4783tr (by decide +kernel) c4783tl_closed c4783tr_closed
noncomputable def c4783 : VerifiedNonhalting4 := ⟨c4783M,
  GhostNGram.check_neverHalts c4783M c4783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4783t_closed)⟩
noncomputable def c4784M : Machine 4 := unpackMachine4 25346315437
noncomputable def c4784tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33340c10f04ffcf3f03fcfff3f3cffc3c3cf3c0030f0c3f300fc0cfc
noncomputable def c4784tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfffcfc0fff3fc33f0fccff303ccfcdff3433233ccf3f
noncomputable def c4784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c4784tl c4784tr
noncomputable def c4784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4784t⟩
theorem c4784tl_closed : every (GhostNGram.checkLocal c4784M c4784S 1) c4784tl.values = true := by
  decide +kernel
theorem c4784tr_closed : every (GhostNGram.checkLocal c4784M c4784S 1) c4784tr.values = true := by
  decide +kernel
theorem c4784t_closed : every (GhostNGram.checkLocal c4784M c4784S 1) c4784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c4784tl c4784tr (by decide +kernel) c4784tl_closed c4784tr_closed
noncomputable def c4784 : VerifiedNonhalting4 := ⟨c4784M,
  GhostNGram.check_neverHalts c4784M c4784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4784t_closed)⟩
noncomputable def c4785M : Machine 4 := unpackMachine4 1035939437
noncomputable def c4785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0040c13ff03fccff3ffc33f00fcc3f0c3c00c3c30f0f3cfc
noncomputable def c4785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cfc0efcc8c0e30cc332cccbcfdf0f4cfdc0c8f32
noncomputable def c4785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c4785tl c4785tr
noncomputable def c4785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4785t⟩
theorem c4785tl_closed : every (GhostNGram.checkLocal c4785M c4785S 1) c4785tl.values = true := by
  decide +kernel
theorem c4785tr_closed : every (GhostNGram.checkLocal c4785M c4785S 1) c4785tr.values = true := by
  decide +kernel
theorem c4785t_closed : every (GhostNGram.checkLocal c4785M c4785S 1) c4785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c4785tl c4785tr (by decide +kernel) c4785tl_closed c4785tr_closed
noncomputable def c4785 : VerifiedNonhalting4 := ⟨c4785M,
  GhostNGram.check_neverHalts c4785M c4785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4785t_closed)⟩
noncomputable def c4786M : Machine 4 := unpackMachine4 1067939437
noncomputable def c4786tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3043fcf004cfc00c3c30f0f3cfc
noncomputable def c4786tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cfc3ef0cc33233f7cfdf0c8c3e
noncomputable def c4786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c4786tl c4786tr
noncomputable def c4786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4786t⟩
theorem c4786tl_closed : every (GhostNGram.checkLocal c4786M c4786S 1) c4786tl.values = true := by
  decide +kernel
theorem c4786tr_closed : every (GhostNGram.checkLocal c4786M c4786S 1) c4786tr.values = true := by
  decide +kernel
theorem c4786t_closed : every (GhostNGram.checkLocal c4786M c4786S 1) c4786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c4786tl c4786tr (by decide +kernel) c4786tl_closed c4786tr_closed
noncomputable def c4786 : VerifiedNonhalting4 := ⟨c4786M,
  GhostNGram.check_neverHalts c4786M c4786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4786t_closed)⟩
noncomputable def c4787M : Machine 4 := unpackMachine4 1032747437
noncomputable def c4787t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cfc0ef0cfc32f3f4c320cc80c10ff300133f0030f0c3c3cf3f0cfd
noncomputable def c4787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4787t⟩
theorem c4787t_closed : every (GhostNGram.checkLocal c4787M c4787S 1) c4787t.values = true := by
  decide +kernel
noncomputable def c4787 : VerifiedNonhalting4 := ⟨c4787M,
  GhostNGram.check_neverHalts c4787M c4787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4787t_closed)⟩
noncomputable def c4788M : Machine 4 := unpackMachine4 1035947437
noncomputable def c4788tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff3ffcf3f03fccff00fcc3f0c3c00c3c30f0f0cfc
noncomputable def c4788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3fccbc0e30cc332cccbcfdc304cfdc0c8f32
noncomputable def c4788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c4788tl c4788tr
noncomputable def c4788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4788t⟩
theorem c4788tl_closed : every (GhostNGram.checkLocal c4788M c4788S 1) c4788tl.values = true := by
  decide +kernel
theorem c4788tr_closed : every (GhostNGram.checkLocal c4788M c4788S 1) c4788tr.values = true := by
  decide +kernel
theorem c4788t_closed : every (GhostNGram.checkLocal c4788M c4788S 1) c4788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c4788tl c4788tr (by decide +kernel) c4788tl_closed c4788tr_closed
noncomputable def c4788 : VerifiedNonhalting4 := ⟨c4788M,
  GhostNGram.check_neverHalts c4788M c4788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4788t_closed)⟩
noncomputable def c4789M : Machine 4 := unpackMachine4 1048747437
noncomputable def c4789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cfc0ef0cfc3233f7cfd0cc8c3d0ff00c133f0030f0c3c3cf3f3c3d
noncomputable def c4789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4789t⟩
theorem c4789t_closed : every (GhostNGram.checkLocal c4789M c4789S 1) c4789t.values = true := by
  decide +kernel
noncomputable def c4789 : VerifiedNonhalting4 := ⟨c4789M,
  GhostNGram.check_neverHalts c4789M c4789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4789t_closed)⟩
noncomputable def c4790M : Machine 4 := unpackMachine4 1064747437
noncomputable def c4790t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3e33cc33233f7cfd30f83fcf007c3c00c3c3033f00c1
noncomputable def c4790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4790t⟩
theorem c4790t_closed : every (GhostNGram.checkLocal c4790M c4790S 1) c4790t.values = true := by
  decide +kernel
noncomputable def c4790 : VerifiedNonhalting4 := ⟨c4790M,
  GhostNGram.check_neverHalts c4790M c4790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4790t_closed)⟩
noncomputable def c4791M : Machine 4 := unpackMachine4 1067947437
noncomputable def c4791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccf30ccbcfdf0cbc3e0307cfc0ff3c3c00c3c3033f0cfd
noncomputable def c4791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4791t⟩
theorem c4791t_closed : every (GhostNGram.checkLocal c4791M c4791S 1) c4791t.values = true := by
  decide +kernel
noncomputable def c4791 : VerifiedNonhalting4 := ⟨c4791M,
  GhostNGram.check_neverHalts c4791M c4791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4791t_closed)⟩
noncomputable def c4792M : Machine 4 := unpackMachine4 1071147437
noncomputable def c4792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333cc33233f7cfdf0fbcfc0ff3c3c00c3c3033f00c1
noncomputable def c4792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4792t⟩
theorem c4792t_closed : every (GhostNGram.checkLocal c4792M c4792S 1) c4792t.values = true := by
  decide +kernel
noncomputable def c4792 : VerifiedNonhalting4 := ⟨c4792M,
  GhostNGram.check_neverHalts c4792M c4792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4792t_closed)⟩
noncomputable def c4793M : Machine 4 := unpackMachine4 4866355437
noncomputable def c4793tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff3ffcf3f03fccff00fcc3f0c3c00c3c30f0f0cfc
noncomputable def c4793tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfc0ffcc8c3333cc332cccbcfdc304cfdc0c8f32
noncomputable def c4793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c4793tl c4793tr
noncomputable def c4793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4793t⟩
theorem c4793tl_closed : every (GhostNGram.checkLocal c4793M c4793S 1) c4793tl.values = true := by
  decide +kernel
theorem c4793tr_closed : every (GhostNGram.checkLocal c4793M c4793S 1) c4793tr.values = true := by
  decide +kernel
theorem c4793t_closed : every (GhostNGram.checkLocal c4793M c4793S 1) c4793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c4793tl c4793tr (by decide +kernel) c4793tl_closed c4793tr_closed
noncomputable def c4793 : VerifiedNonhalting4 := ⟨c4793M,
  GhostNGram.check_neverHalts c4793M c4793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4793t_closed)⟩
noncomputable def c4794M : Machine 4 := unpackMachine4 12546355437
noncomputable def c4794tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3043fc3ff3ffcf0f0cfc00c3c3003c3cfc
noncomputable def c4794tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3fcc00f303c03333f7cfd0cc8cf3
noncomputable def c4794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c4794tl c4794tr
noncomputable def c4794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4794t⟩
theorem c4794tl_closed : every (GhostNGram.checkLocal c4794M c4794S 1) c4794tl.values = true := by
  decide +kernel
theorem c4794tr_closed : every (GhostNGram.checkLocal c4794M c4794S 1) c4794tr.values = true := by
  decide +kernel
theorem c4794t_closed : every (GhostNGram.checkLocal c4794M c4794S 1) c4794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c4794tl c4794tr (by decide +kernel) c4794tl_closed c4794tr_closed
noncomputable def c4794 : VerifiedNonhalting4 := ⟨c4794M,
  GhostNGram.check_neverHalts c4794M c4794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4794t_closed)⟩
noncomputable def c4795M : Machine 4 := unpackMachine4 17666355437
noncomputable def c4795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfc3f0ccbcfdf0cbc330307cfc0ff3c3c00c3c3033f0cfd
noncomputable def c4795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4795t⟩
theorem c4795t_closed : every (GhostNGram.checkLocal c4795M c4795S 1) c4795t.values = true := by
  decide +kernel
noncomputable def c4795 : VerifiedNonhalting4 := ⟨c4795M,
  GhostNGram.check_neverHalts c4795M c4795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4795t_closed)⟩
noncomputable def c4796M : Machine 4 := unpackMachine4 25346355437
noncomputable def c4796tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f043fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c4796tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0fccff3f3f433233cfc3f
noncomputable def c4796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4796tl c4796tr
noncomputable def c4796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4796t⟩
theorem c4796tl_closed : every (GhostNGram.checkLocal c4796M c4796S 1) c4796tl.values = true := by
  decide +kernel
theorem c4796tr_closed : every (GhostNGram.checkLocal c4796M c4796S 1) c4796tr.values = true := by
  decide +kernel
theorem c4796t_closed : every (GhostNGram.checkLocal c4796M c4796S 1) c4796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4796tl c4796tr (by decide +kernel) c4796tl_closed c4796tr_closed
noncomputable def c4796 : VerifiedNonhalting4 := ⟨c4796M,
  GhostNGram.check_neverHalts c4796M c4796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4796t_closed)⟩
noncomputable def c4797M : Machine 4 := unpackMachine4 1026371437
noncomputable def c4797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33233cccfdfff00c1f3f7cfc0ff3c3c00c3c3033f0ffc
noncomputable def c4797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4797t⟩
theorem c4797t_closed : every (GhostNGram.checkLocal c4797M c4797S 1) c4797t.values = true := by
  decide +kernel
noncomputable def c4797 : VerifiedNonhalting4 := ⟨c4797M,
  GhostNGram.check_neverHalts c4797M c4797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4797t_closed)⟩
noncomputable def c4798M : Machine 4 := unpackMachine4 1026379437
noncomputable def c4798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10ff0ffcfff0cfc00c3c30f0f3cfc
noncomputable def c4798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc33233ccffd33f7cfd0ff7ffd
noncomputable def c4798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c4798tl c4798tr
noncomputable def c4798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4798t⟩
theorem c4798tl_closed : every (GhostNGram.checkLocal c4798M c4798S 1) c4798tl.values = true := by
  decide +kernel
theorem c4798tr_closed : every (GhostNGram.checkLocal c4798M c4798S 1) c4798tr.values = true := by
  decide +kernel
theorem c4798t_closed : every (GhostNGram.checkLocal c4798M c4798S 1) c4798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c4798tl c4798tr (by decide +kernel) c4798tl_closed c4798tr_closed
noncomputable def c4798 : VerifiedNonhalting4 := ⟨c4798M,
  GhostNGram.check_neverHalts c4798M c4798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4798t_closed)⟩
noncomputable def c4799M : Machine 4 := unpackMachine4 1029587437
noncomputable def c4799tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc03073fcf3f03fc3ff00fcc3f0c3c00c3c30f0f0cfc
noncomputable def c4799tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3cf38fceff38f32fcc833233f7cfdccc83ce
noncomputable def c4799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c4799tl c4799tr
noncomputable def c4799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4799t⟩
theorem c4799tl_closed : every (GhostNGram.checkLocal c4799M c4799S 1) c4799tl.values = true := by
  decide +kernel
theorem c4799tr_closed : every (GhostNGram.checkLocal c4799M c4799S 1) c4799tr.values = true := by
  decide +kernel
theorem c4799t_closed : every (GhostNGram.checkLocal c4799M c4799S 1) c4799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c4799tl c4799tr (by decide +kernel) c4799tl_closed c4799tr_closed
noncomputable def c4799 : VerifiedNonhalting4 := ⟨c4799M,
  GhostNGram.check_neverHalts c4799M c4799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4799t_closed)⟩
noncomputable def c4800M : Machine 4 := unpackMachine4 1035987437
noncomputable def c4800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfd03070c13ff03fccff3ffc33f00fcc3f0c3c00c3c30f0f3cfc
noncomputable def c4800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf330cccf33f383cecf3bfce033bf32003b33200c83323ccb0ce
noncomputable def c4800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4800tl c4800tr
noncomputable def c4800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4800t⟩
theorem c4800tl_closed : every (GhostNGram.checkLocal c4800M c4800S 1) c4800tl.values = true := by
  decide +kernel
theorem c4800tr_closed : every (GhostNGram.checkLocal c4800M c4800S 1) c4800tr.values = true := by
  decide +kernel
theorem c4800t_closed : every (GhostNGram.checkLocal c4800M c4800S 1) c4800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4800tl c4800tr (by decide +kernel) c4800tl_closed c4800tr_closed
noncomputable def c4800 : VerifiedNonhalting4 := ⟨c4800M,
  GhostNGram.check_neverHalts c4800M c4800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4800t_closed)⟩
noncomputable def c4801M : Machine 4 := unpackMachine4 1051987437
noncomputable def c4801tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c4801tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7ffc03043fc03f0cfcf3f0ffc
noncomputable def c4801tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c4801tll c4801tlr
noncomputable def c4801trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc38c0ef0383323ff7ffd00c800e
noncomputable def c4801trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf3333cffcefc383ce3f38c33
noncomputable def c4801tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c4801trl c4801trr
noncomputable def c4801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4801tl c4801tr
noncomputable def c4801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4801t⟩
theorem c4801tll_closed : every (GhostNGram.checkLocal c4801M c4801S 1) c4801tll.values = true := by
  decide +kernel
theorem c4801tlr_closed : every (GhostNGram.checkLocal c4801M c4801S 1) c4801tlr.values = true := by
  decide +kernel
theorem c4801tl_closed : every (GhostNGram.checkLocal c4801M c4801S 1) c4801tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c4801tll c4801tlr (by decide +kernel) c4801tll_closed c4801tlr_closed
theorem c4801trl_closed : every (GhostNGram.checkLocal c4801M c4801S 1) c4801trl.values = true := by
  decide +kernel
theorem c4801trr_closed : every (GhostNGram.checkLocal c4801M c4801S 1) c4801trr.values = true := by
  decide +kernel
theorem c4801tr_closed : every (GhostNGram.checkLocal c4801M c4801S 1) c4801tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c4801trl c4801trr (by decide +kernel) c4801trl_closed c4801trr_closed
theorem c4801t_closed : every (GhostNGram.checkLocal c4801M c4801S 1) c4801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4801tl c4801tr (by decide +kernel) c4801tl_closed c4801tr_closed
noncomputable def c4801 : VerifiedNonhalting4 := ⟨c4801M,
  GhostNGram.check_neverHalts c4801M c4801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4801t_closed)⟩
noncomputable def c4802M : Machine 4 := unpackMachine4 1061587437
noncomputable def c4802t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff8cf30ffbcfd0cc8ffe0307cfc0ff3c3c00c3c3033f0cfd
noncomputable def c4802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4802t⟩
theorem c4802t_closed : every (GhostNGram.checkLocal c4802M c4802S 1) c4802t.values = true := by
  decide +kernel
noncomputable def c4802 : VerifiedNonhalting4 := ⟨c4802M,
  GhostNGram.check_neverHalts c4802M c4802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4802t_closed)⟩
noncomputable def c4803M : Machine 4 := unpackMachine4 1064787437
noncomputable def c4803t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe33cc3fef3f43323ff83fc0307c3c00c3c3033f0cfd
noncomputable def c4803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4803t⟩
theorem c4803t_closed : every (GhostNGram.checkLocal c4803M c4803S 1) c4803t.values = true := by
  decide +kernel
noncomputable def c4803 : VerifiedNonhalting4 := ⟨c4803M,
  GhostNGram.check_neverHalts c4803M c4803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4803t_closed)⟩
noncomputable def c4804M : Machine 4 := unpackMachine4 1067987437
noncomputable def c4804tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd0ff00c133f4cfc00c3c30f0f3cfc
noncomputable def c4804tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf33ffbffef0cfcfe0ccbc3e33f83fe
noncomputable def c4804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4804tl c4804tr
noncomputable def c4804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4804t⟩
theorem c4804tl_closed : every (GhostNGram.checkLocal c4804M c4804S 1) c4804tl.values = true := by
  decide +kernel
theorem c4804tr_closed : every (GhostNGram.checkLocal c4804M c4804S 1) c4804tr.values = true := by
  decide +kernel
theorem c4804t_closed : every (GhostNGram.checkLocal c4804M c4804S 1) c4804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4804tl c4804tr (by decide +kernel) c4804tl_closed c4804tr_closed
noncomputable def c4804 : VerifiedNonhalting4 := ⟨c4804M,
  GhostNGram.check_neverHalts c4804M c4804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4804t_closed)⟩
noncomputable def c4805M : Machine 4 := unpackMachine4 1077587437
noncomputable def c4805tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c4805tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33ffbffe33cc3320f04cfdf3f43fe
noncomputable def c4805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c4805tl c4805tr
noncomputable def c4805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4805t⟩
theorem c4805tl_closed : every (GhostNGram.checkLocal c4805M c4805S 1) c4805tl.values = true := by
  decide +kernel
theorem c4805tr_closed : every (GhostNGram.checkLocal c4805M c4805S 1) c4805tr.values = true := by
  decide +kernel
theorem c4805t_closed : every (GhostNGram.checkLocal c4805M c4805S 1) c4805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c4805tl c4805tr (by decide +kernel) c4805tl_closed c4805tr_closed
noncomputable def c4805 : VerifiedNonhalting4 := ⟨c4805M,
  GhostNGram.check_neverHalts c4805M c4805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4805t_closed)⟩
noncomputable def c4806M : Machine 4 := unpackMachine4 2306395437
noncomputable def c4806tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc03073fcf3f03fc3ff00fcc3f0c3c00c3c30f0f0cfc
noncomputable def c4806tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff3cc3cfcf3cf32fcc833233f7cfdccc8cf3
noncomputable def c4806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c4806tl c4806tr
noncomputable def c4806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4806t⟩
theorem c4806tl_closed : every (GhostNGram.checkLocal c4806M c4806S 1) c4806tl.values = true := by
  decide +kernel
theorem c4806tr_closed : every (GhostNGram.checkLocal c4806M c4806S 1) c4806tr.values = true := by
  decide +kernel
theorem c4806t_closed : every (GhostNGram.checkLocal c4806M c4806S 1) c4806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c4806tl c4806tr (by decide +kernel) c4806tl_closed c4806tr_closed
noncomputable def c4806 : VerifiedNonhalting4 := ⟨c4806M,
  GhostNGram.check_neverHalts c4806M c4806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4806t_closed)⟩
noncomputable def c4807M : Machine 4 := unpackMachine4 3586395437
noncomputable def c4807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf040fd3ff3ffc0304cfcf3f03f000c3c30f0f03fc
noncomputable def c4807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf3fcfff30f3c33233cc3fd33f7cfdcff43f3
noncomputable def c4807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c4807tl c4807tr
noncomputable def c4807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4807t⟩
theorem c4807tl_closed : every (GhostNGram.checkLocal c4807M c4807S 1) c4807tl.values = true := by
  decide +kernel
theorem c4807tr_closed : every (GhostNGram.checkLocal c4807M c4807S 1) c4807tr.values = true := by
  decide +kernel
theorem c4807t_closed : every (GhostNGram.checkLocal c4807M c4807S 1) c4807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c4807tl c4807tr (by decide +kernel) c4807tl_closed c4807tr_closed
noncomputable def c4807 : VerifiedNonhalting4 := ⟨c4807M,
  GhostNGram.check_neverHalts c4807M c4807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4807t_closed)⟩
noncomputable def c4808M : Machine 4 := unpackMachine4 6146395437
noncomputable def c4808tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fc30ff3c3fc00ff0f0fcfc3f303fc0c3f0f03cfc0f000f0000c3f030c03c330fc
noncomputable def c4808tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0703c100304fffcffff300c10fff0cffcf3ff00ffc3cff3f3fcc3ff33ffc
noncomputable def c4808tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209916) c4808tll c4808tlr
noncomputable def c4808trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfcc8ff32f3ccb0f3233cc83f32f0ccb033230ccbf0fdf0f04f0fd00cc80f32
noncomputable def c4808trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3ff3cf0cf3cc0cff033f33cffcfcf33f33cfcf30f3000cc30f30cfcf000f
noncomputable def c4808tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261938) c4808trl c4808trr
noncomputable def c4808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50113) c4808tl c4808tr
noncomputable def c4808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4808t⟩
theorem c4808tll_closed : every (GhostNGram.checkLocal c4808M c4808S 2) c4808tll.values = true := by
  decide +kernel
theorem c4808tlr_closed : every (GhostNGram.checkLocal c4808M c4808S 2) c4808tlr.values = true := by
  decide +kernel
theorem c4808tl_closed : every (GhostNGram.checkLocal c4808M c4808S 2) c4808tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209916) c4808tll c4808tlr (by decide +kernel) c4808tll_closed c4808tlr_closed
theorem c4808trl_closed : every (GhostNGram.checkLocal c4808M c4808S 2) c4808trl.values = true := by
  decide +kernel
theorem c4808trr_closed : every (GhostNGram.checkLocal c4808M c4808S 2) c4808trr.values = true := by
  decide +kernel
theorem c4808tr_closed : every (GhostNGram.checkLocal c4808M c4808S 2) c4808tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261938) c4808trl c4808trr (by decide +kernel) c4808trl_closed c4808trr_closed
theorem c4808t_closed : every (GhostNGram.checkLocal c4808M c4808S 2) c4808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50113) c4808tl c4808tr (by decide +kernel) c4808tl_closed c4808tr_closed
noncomputable def c4808 : VerifiedNonhalting4 := ⟨c4808M,
  GhostNGram.check_neverHalts c4808M c4808S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4808t_closed)⟩
noncomputable def c4809M : Machine 4 := unpackMachine4 8706395437
noncomputable def c4809tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff0cfcf3f0f3cf0f033cfcf0ff0f3c03f0fcc0030f0c033033c3ff0
noncomputable def c4809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf0fcc33233ccff33ff7cfd0ff43c1fff00c133f7ffd
noncomputable def c4809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c4809tl c4809tr
noncomputable def c4809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4809t⟩
theorem c4809tl_closed : every (GhostNGram.checkLocal c4809M c4809S 1) c4809tl.values = true := by
  decide +kernel
theorem c4809tr_closed : every (GhostNGram.checkLocal c4809M c4809S 1) c4809tr.values = true := by
  decide +kernel
theorem c4809t_closed : every (GhostNGram.checkLocal c4809M c4809S 1) c4809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c4809tl c4809tr (by decide +kernel) c4809tl_closed c4809tr_closed
noncomputable def c4809 : VerifiedNonhalting4 := ⟨c4809M,
  GhostNGram.check_neverHalts c4809M c4809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4809t_closed)⟩
noncomputable def c4810M : Machine 4 := unpackMachine4 9986395437
noncomputable def c4810tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f3cf000c3c30fcc03f0
noncomputable def c4810tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1fff030103043fc03f0cfcf3f0ffc
noncomputable def c4810tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c4810tll c4810tlr
noncomputable def c4810trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33fff40320ccbcfd3cf7f3d33f4ffd
noncomputable def c4810trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cf03cccf33fccccf
noncomputable def c4810tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c4810trl c4810trr
noncomputable def c4810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c4810tl c4810tr
noncomputable def c4810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4810t⟩
theorem c4810tll_closed : every (GhostNGram.checkLocal c4810M c4810S 1) c4810tll.values = true := by
  decide +kernel
theorem c4810tlr_closed : every (GhostNGram.checkLocal c4810M c4810S 1) c4810tlr.values = true := by
  decide +kernel
theorem c4810tl_closed : every (GhostNGram.checkLocal c4810M c4810S 1) c4810tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c4810tll c4810tlr (by decide +kernel) c4810tll_closed c4810tlr_closed
theorem c4810trl_closed : every (GhostNGram.checkLocal c4810M c4810S 1) c4810trl.values = true := by
  decide +kernel
theorem c4810trr_closed : every (GhostNGram.checkLocal c4810M c4810S 1) c4810trr.values = true := by
  decide +kernel
theorem c4810tr_closed : every (GhostNGram.checkLocal c4810M c4810S 1) c4810tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c4810trl c4810trr (by decide +kernel) c4810trl_closed c4810trr_closed
theorem c4810t_closed : every (GhostNGram.checkLocal c4810M c4810S 1) c4810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c4810tl c4810tr (by decide +kernel) c4810tl_closed c4810tr_closed
noncomputable def c4810 : VerifiedNonhalting4 := ⟨c4810M,
  GhostNGram.check_neverHalts c4810M c4810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4810t_closed)⟩
noncomputable def c4811M : Machine 4 := unpackMachine4 12546395437
noncomputable def c4811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f40c10f04ffcf3f03fcfff3f3cffc3c3c03c0030f0c3f30f3c0cfc
noncomputable def c4811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cf0ff03c30ffc3c00f33ccff300ccffdfff43320cccc0f
noncomputable def c4811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4811tl c4811tr
noncomputable def c4811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4811t⟩
theorem c4811tl_closed : every (GhostNGram.checkLocal c4811M c4811S 1) c4811tl.values = true := by
  decide +kernel
theorem c4811tr_closed : every (GhostNGram.checkLocal c4811M c4811S 1) c4811tr.values = true := by
  decide +kernel
theorem c4811t_closed : every (GhostNGram.checkLocal c4811M c4811S 1) c4811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4811tl c4811tr (by decide +kernel) c4811tl_closed c4811tr_closed
noncomputable def c4811 : VerifiedNonhalting4 := ⟨c4811M,
  GhostNGram.check_neverHalts c4811M c4811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4811t_closed)⟩
noncomputable def c4812M : Machine 4 := unpackMachine4 15106395437
noncomputable def c4812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33cfcfd0cc83ff0307cfc0ff3c3c00c3c3033f0cfd
noncomputable def c4812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4812t⟩
theorem c4812t_closed : every (GhostNGram.checkLocal c4812M c4812S 1) c4812t.values = true := by
  decide +kernel
noncomputable def c4812 : VerifiedNonhalting4 := ⟨c4812M,
  GhostNGram.check_neverHalts c4812M c4812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4812t_closed)⟩
noncomputable def c4813M : Machine 4 := unpackMachine4 16386395437
noncomputable def c4813t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccf3f3f43320ffc3fc0307c3c00c3c3033f0cfd
noncomputable def c4813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4813t⟩
theorem c4813t_closed : every (GhostNGram.checkLocal c4813M c4813S 1) c4813t.values = true := by
  decide +kernel
noncomputable def c4813 : VerifiedNonhalting4 := ⟨c4813M,
  GhostNGram.check_neverHalts c4813M c4813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4813t_closed)⟩
noncomputable def c4814M : Machine 4 := unpackMachine4 18946395437
noncomputable def c4814tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd0ff00c133f4cfc00c3c30f0f3cfc
noncomputable def c4814tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cccf3f0ffcff
noncomputable def c4814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4814tl c4814tr
noncomputable def c4814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4814t⟩
theorem c4814tl_closed : every (GhostNGram.checkLocal c4814M c4814S 1) c4814tl.values = true := by
  decide +kernel
theorem c4814tr_closed : every (GhostNGram.checkLocal c4814M c4814S 1) c4814tr.values = true := by
  decide +kernel
theorem c4814t_closed : every (GhostNGram.checkLocal c4814M c4814S 1) c4814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4814tl c4814tr (by decide +kernel) c4814tl_closed c4814tr_closed
noncomputable def c4814 : VerifiedNonhalting4 := ⟨c4814M,
  GhostNGram.check_neverHalts c4814M c4814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4814t_closed)⟩
noncomputable def c4815M : Machine 4 := unpackMachine4 21506395437
noncomputable def c4815tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c4815tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3fcc3ff3ffc3320f04cfdf3f4cf3
noncomputable def c4815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c4815tl c4815tr
noncomputable def c4815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4815t⟩
theorem c4815tl_closed : every (GhostNGram.checkLocal c4815M c4815S 1) c4815tl.values = true := by
  decide +kernel
theorem c4815tr_closed : every (GhostNGram.checkLocal c4815M c4815S 1) c4815tr.values = true := by
  decide +kernel
theorem c4815t_closed : every (GhostNGram.checkLocal c4815M c4815S 1) c4815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c4815tl c4815tr (by decide +kernel) c4815tl_closed c4815tr_closed
noncomputable def c4815 : VerifiedNonhalting4 := ⟨c4815M,
  GhostNGram.check_neverHalts c4815M c4815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4815t_closed)⟩
noncomputable def c4816M : Machine 4 := unpackMachine4 22786395437
noncomputable def c4816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f043fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c4816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffc3f33fcc3fffff4332f3f43fd3ff4cf3
noncomputable def c4816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4816tl c4816tr
noncomputable def c4816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4816t⟩
theorem c4816tl_closed : every (GhostNGram.checkLocal c4816M c4816S 1) c4816tl.values = true := by
  decide +kernel
theorem c4816tr_closed : every (GhostNGram.checkLocal c4816M c4816S 1) c4816tr.values = true := by
  decide +kernel
theorem c4816t_closed : every (GhostNGram.checkLocal c4816M c4816S 1) c4816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4816tl c4816tr (by decide +kernel) c4816tl_closed c4816tr_closed
noncomputable def c4816 : VerifiedNonhalting4 := ⟨c4816M,
  GhostNGram.check_neverHalts c4816M c4816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4816t_closed)⟩
noncomputable def c4817M : Machine 4 := unpackMachine4 25346395437
noncomputable def c4817tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3043fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c4817tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3fcc3ff3ffccf333f7cfd0cc83f3
noncomputable def c4817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c4817tl c4817tr
noncomputable def c4817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4817t⟩
theorem c4817tl_closed : every (GhostNGram.checkLocal c4817M c4817S 1) c4817tl.values = true := by
  decide +kernel
theorem c4817tr_closed : every (GhostNGram.checkLocal c4817M c4817S 1) c4817tr.values = true := by
  decide +kernel
theorem c4817t_closed : every (GhostNGram.checkLocal c4817M c4817S 1) c4817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c4817tl c4817tr (by decide +kernel) c4817tl_closed c4817tr_closed
noncomputable def c4817 : VerifiedNonhalting4 := ⟨c4817M,
  GhostNGram.check_neverHalts c4817M c4817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4817t_closed)⟩
noncomputable def c4818M : Machine 4 := unpackMachine4 1055051457
noncomputable def c4818tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303f0cf3c003f0cc3c33fc0c03c30cf0ccf0003c0c0f030cc00030300c0cc3033cc0c3f0
noncomputable def c4818tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccf0403c10cf043cc10c30730c1cf3073f01cf007330133ff003fc30ff00ffccc00400c1
noncomputable def c4818tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52476) c4818tll c4818tlr
noncomputable def c4818trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc83fcdcff3433cd0f3373ccdccf3430cdccc373f0d0f0373fc10c037300dcf03730cd
noncomputable def c4818trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff30f3cc33f3cf0cc0c330f0cc30f30c0cc0f0e33c38030e30038cc0e30c3b3033
noncomputable def c4818tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c4818trl c4818trr
noncomputable def c4818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c4818tl c4818tr
noncomputable def c4818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c4818t⟩
theorem c4818tll_closed : every (GhostNGram.checkLocal c4818M c4818S 2) c4818tll.values = true := by
  decide +kernel
theorem c4818tlr_closed : every (GhostNGram.checkLocal c4818M c4818S 2) c4818tlr.values = true := by
  decide +kernel
theorem c4818tl_closed : every (GhostNGram.checkLocal c4818M c4818S 2) c4818tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52476) c4818tll c4818tlr (by decide +kernel) c4818tll_closed c4818tlr_closed
theorem c4818trl_closed : every (GhostNGram.checkLocal c4818M c4818S 2) c4818trl.values = true := by
  decide +kernel
theorem c4818trr_closed : every (GhostNGram.checkLocal c4818M c4818S 2) c4818trr.values = true := by
  decide +kernel
theorem c4818tr_closed : every (GhostNGram.checkLocal c4818M c4818S 2) c4818tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c4818trl c4818trr (by decide +kernel) c4818trl_closed c4818trr_closed
theorem c4818t_closed : every (GhostNGram.checkLocal c4818M c4818S 2) c4818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c4818tl c4818tr (by decide +kernel) c4818tl_closed c4818tr_closed
noncomputable def c4818 : VerifiedNonhalting4 := ⟨c4818M,
  GhostNGram.check_neverHalts c4818M c4818S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4818t_closed)⟩
noncomputable def c4819M : Machine 4 := unpackMachine4 1087051457
noncomputable def c4819t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f30c3340332300fb3001000c0c03c00ff000c1
noncomputable def c4819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c4819t⟩
theorem c4819t_closed : every (GhostNGram.checkLocal c4819M c4819S 2) c4819t.values = true := by
  decide +kernel
noncomputable def c4819 : VerifiedNonhalting4 := ⟨c4819M,
  GhostNGram.check_neverHalts c4819M c4819S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4819t_closed)⟩
noncomputable def c4820M : Machine 4 := unpackMachine4 1029467457
noncomputable def c4820t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cf00e33ccf320ccb332fcc8ccd03070c13ff00300ff33fcfff3ccd
noncomputable def c4820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4820t⟩
theorem c4820t_closed : every (GhostNGram.checkLocal c4820M c4820S 1) c4820t.values = true := by
  decide +kernel
noncomputable def c4820 : VerifiedNonhalting4 := ⟨c4820M,
  GhostNGram.check_neverHalts c4820M c4820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4820t_closed)⟩
noncomputable def c4821M : Machine 4 := unpackMachine4 1032667457
noncomputable def c4821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c13037ffc00040c10ff33fc00c00fcc3f0ffc
noncomputable def c4821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cff32c038c330ccb332f334032c0c8f32
noncomputable def c4821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4821tl c4821tr
noncomputable def c4821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4821t⟩
theorem c4821tl_closed : every (GhostNGram.checkLocal c4821M c4821S 1) c4821tl.values = true := by
  decide +kernel
theorem c4821tr_closed : every (GhostNGram.checkLocal c4821M c4821S 1) c4821tr.values = true := by
  decide +kernel
theorem c4821t_closed : every (GhostNGram.checkLocal c4821M c4821S 1) c4821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4821tl c4821tr (by decide +kernel) c4821tl_closed c4821tr_closed
noncomputable def c4821 : VerifiedNonhalting4 := ⟨c4821M,
  GhostNGram.check_neverHalts c4821M c4821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4821t_closed)⟩
noncomputable def c4822M : Machine 4 := unpackMachine4 1035867457
noncomputable def c4822tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0d3337ffc03070c10ff33fc00c00fcc3f0ffc
noncomputable def c4822tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf00e30cccf3ccc8f3200cb0320ccbf32
noncomputable def c4822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c4822tl c4822tr
noncomputable def c4822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4822t⟩
theorem c4822tl_closed : every (GhostNGram.checkLocal c4822M c4822S 1) c4822tl.values = true := by
  decide +kernel
theorem c4822tr_closed : every (GhostNGram.checkLocal c4822M c4822S 1) c4822tr.values = true := by
  decide +kernel
theorem c4822t_closed : every (GhostNGram.checkLocal c4822M c4822S 1) c4822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c4822tl c4822tr (by decide +kernel) c4822tl_closed c4822tr_closed
noncomputable def c4822 : VerifiedNonhalting4 := ⟨c4822M,
  GhostNGram.check_neverHalts c4822M c4822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4822t_closed)⟩
noncomputable def c4823M : Machine 4 := unpackMachine4 1045467457
noncomputable def c4823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc332003b00e03040cd00c0c300ff0ccd
noncomputable def c4823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4823t⟩
theorem c4823t_closed : every (GhostNGram.checkLocal c4823M c4823S 1) c4823t.values = true := by
  decide +kernel
noncomputable def c4823 : VerifiedNonhalting4 := ⟨c4823M,
  GhostNGram.check_neverHalts c4823M c4823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4823t_closed)⟩
noncomputable def c4824M : Machine 4 := unpackMachine4 1048667457
noncomputable def c4824tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc0ff33fc3ff0cfc00c00fcc3f3cfc
noncomputable def c4824tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303400dc0340c1c004c01f0070c1
noncomputable def c4824tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c4824tll c4824tlr
noncomputable def c4824trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf32f0c8332cccb0323337ccd00c8c32
noncomputable def c4824trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cfc0e003b00e3038c33
noncomputable def c4824tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c4824trl c4824trr
noncomputable def c4824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c4824tl c4824tr
noncomputable def c4824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4824t⟩
theorem c4824tll_closed : every (GhostNGram.checkLocal c4824M c4824S 1) c4824tll.values = true := by
  decide +kernel
theorem c4824tlr_closed : every (GhostNGram.checkLocal c4824M c4824S 1) c4824tlr.values = true := by
  decide +kernel
theorem c4824tl_closed : every (GhostNGram.checkLocal c4824M c4824S 1) c4824tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c4824tll c4824tlr (by decide +kernel) c4824tll_closed c4824tlr_closed
theorem c4824trl_closed : every (GhostNGram.checkLocal c4824M c4824S 1) c4824trl.values = true := by
  decide +kernel
theorem c4824trr_closed : every (GhostNGram.checkLocal c4824M c4824S 1) c4824trr.values = true := by
  decide +kernel
theorem c4824tr_closed : every (GhostNGram.checkLocal c4824M c4824S 1) c4824tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c4824trl c4824trr (by decide +kernel) c4824trl_closed c4824trr_closed
theorem c4824t_closed : every (GhostNGram.checkLocal c4824M c4824S 1) c4824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c4824tl c4824tr (by decide +kernel) c4824tl_closed c4824tr_closed
noncomputable def c4824 : VerifiedNonhalting4 := ⟨c4824M,
  GhostNGram.check_neverHalts c4824M c4824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4824t_closed)⟩
noncomputable def c4825M : Machine 4 := unpackMachine4 1051867457
noncomputable def c4825tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0df0340c13ff3ffcc307cfc0ff30fc00c00fc33f33fc
noncomputable def c4825tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3ccc33fccb00ef0cc332ccc8c32f337032f0c8f32
noncomputable def c4825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4825tl c4825tr
noncomputable def c4825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4825t⟩
theorem c4825tl_closed : every (GhostNGram.checkLocal c4825M c4825S 1) c4825tl.values = true := by
  decide +kernel
theorem c4825tr_closed : every (GhostNGram.checkLocal c4825M c4825S 1) c4825tr.values = true := by
  decide +kernel
theorem c4825t_closed : every (GhostNGram.checkLocal c4825M c4825S 1) c4825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4825tl c4825tr (by decide +kernel) c4825tl_closed c4825tr_closed
noncomputable def c4825 : VerifiedNonhalting4 := ⟨c4825M,
  GhostNGram.check_neverHalts c4825M c4825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4825t_closed)⟩
noncomputable def c4826M : Machine 4 := unpackMachine4 1055067457
noncomputable def c4826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304c0d3ff3ffc0307cfc0ff30fc00c00fc33f33fc
noncomputable def c4826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3c038c33f0cf3323ccb0323337ccd0ccbf32
noncomputable def c4826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c4826tl c4826tr
noncomputable def c4826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4826t⟩
theorem c4826tl_closed : every (GhostNGram.checkLocal c4826M c4826S 1) c4826tl.values = true := by
  decide +kernel
theorem c4826tr_closed : every (GhostNGram.checkLocal c4826M c4826S 1) c4826tr.values = true := by
  decide +kernel
theorem c4826t_closed : every (GhostNGram.checkLocal c4826M c4826S 1) c4826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c4826tl c4826tr (by decide +kernel) c4826tl_closed c4826tr_closed
noncomputable def c4826 : VerifiedNonhalting4 := ⟨c4826M,
  GhostNGram.check_neverHalts c4826M c4826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4826t_closed)⟩
noncomputable def c4827M : Machine 4 := unpackMachine4 1061467457
noncomputable def c4827tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3340c1c3040cdcff0ffc00c0c300ff3ffc
noncomputable def c4827tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf300fb03e33ccf32f334332cccbf32
noncomputable def c4827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4827tl c4827tr
noncomputable def c4827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4827t⟩
theorem c4827tl_closed : every (GhostNGram.checkLocal c4827M c4827S 1) c4827tl.values = true := by
  decide +kernel
theorem c4827tr_closed : every (GhostNGram.checkLocal c4827M c4827S 1) c4827tr.values = true := by
  decide +kernel
theorem c4827t_closed : every (GhostNGram.checkLocal c4827M c4827S 1) c4827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4827tl c4827tr (by decide +kernel) c4827tl_closed c4827tr_closed
noncomputable def c4827 : VerifiedNonhalting4 := ⟨c4827M,
  GhostNGram.check_neverHalts c4827M c4827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4827t_closed)⟩
noncomputable def c4828M : Machine 4 := unpackMachine4 1064667457
noncomputable def c4828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd30040c1c304ffc00c03fccff3ffc
noncomputable def c4828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf03e33cff320ccb3323cc803e
noncomputable def c4828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c4828tl c4828tr
noncomputable def c4828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4828t⟩
theorem c4828tl_closed : every (GhostNGram.checkLocal c4828M c4828S 1) c4828tl.values = true := by
  decide +kernel
theorem c4828tr_closed : every (GhostNGram.checkLocal c4828M c4828S 1) c4828tr.values = true := by
  decide +kernel
theorem c4828t_closed : every (GhostNGram.checkLocal c4828M c4828S 1) c4828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c4828tl c4828tr (by decide +kernel) c4828tl_closed c4828tr_closed
noncomputable def c4828 : VerifiedNonhalting4 := ⟨c4828M,
  GhostNGram.check_neverHalts c4828M c4828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4828t_closed)⟩
noncomputable def c4829M : Machine 4 := unpackMachine4 1067867457
noncomputable def c4829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0df0340c13ff3ffcc307cfc0ff30fc00c00fc33f33fc
noncomputable def c4829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3c0f8c33f0cf3323cc8c32f3370320ccbf32
noncomputable def c4829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4829tl c4829tr
noncomputable def c4829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4829t⟩
theorem c4829tl_closed : every (GhostNGram.checkLocal c4829M c4829S 1) c4829tl.values = true := by
  decide +kernel
theorem c4829tr_closed : every (GhostNGram.checkLocal c4829M c4829S 1) c4829tr.values = true := by
  decide +kernel
theorem c4829t_closed : every (GhostNGram.checkLocal c4829M c4829S 1) c4829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4829tl c4829tr (by decide +kernel) c4829tl_closed c4829tr_closed
noncomputable def c4829 : VerifiedNonhalting4 := ⟨c4829M,
  GhostNGram.check_neverHalts c4829M c4829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4829t_closed)⟩
noncomputable def c4830M : Machine 4 := unpackMachine4 1071067457
noncomputable def c4830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3037ffc03070c10ff33fc00c00fcc3f0ffc
noncomputable def c4830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03e30cccf3ccc8f32f3370320ccbf32
noncomputable def c4830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4830tl c4830tr
noncomputable def c4830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4830t⟩
theorem c4830tl_closed : every (GhostNGram.checkLocal c4830M c4830S 1) c4830tl.values = true := by
  decide +kernel
theorem c4830tr_closed : every (GhostNGram.checkLocal c4830M c4830S 1) c4830tr.values = true := by
  decide +kernel
theorem c4830t_closed : every (GhostNGram.checkLocal c4830M c4830S 1) c4830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4830tl c4830tr (by decide +kernel) c4830tl_closed c4830tr_closed
noncomputable def c4830 : VerifiedNonhalting4 := ⟨c4830M,
  GhostNGram.check_neverHalts c4830M c4830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4830t_closed)⟩
noncomputable def c4831M : Machine 4 := unpackMachine4 1077467457
noncomputable def c4831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd03043c13334ff000c0cf00fc03fc
noncomputable def c4831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3fe33cf0fe0ccb03e03f83fe
noncomputable def c4831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c4831tl c4831tr
noncomputable def c4831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4831t⟩
theorem c4831tl_closed : every (GhostNGram.checkLocal c4831M c4831S 1) c4831tl.values = true := by
  decide +kernel
theorem c4831tr_closed : every (GhostNGram.checkLocal c4831M c4831S 1) c4831tr.values = true := by
  decide +kernel
theorem c4831t_closed : every (GhostNGram.checkLocal c4831M c4831S 1) c4831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c4831tl c4831tr (by decide +kernel) c4831tl_closed c4831tr_closed
noncomputable def c4831 : VerifiedNonhalting4 := ⟨c4831M,
  GhostNGram.check_neverHalts c4831M c4831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4831t_closed)⟩
noncomputable def c4832M : Machine 4 := unpackMachine4 1080667457
noncomputable def c4832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cf03e0cfb33e3304ccd00c03fc0304332
noncomputable def c4832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4832t⟩
theorem c4832t_closed : every (GhostNGram.checkLocal c4832M c4832S 1) c4832t.values = true := by
  decide +kernel
noncomputable def c4832 : VerifiedNonhalting4 := ⟨c4832M,
  GhostNGram.check_neverHalts c4832M c4832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4832t_closed)⟩
noncomputable def c4833M : Machine 4 := unpackMachine4 1087067457
noncomputable def c4833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30ccb03e03040300ff0ccd
noncomputable def c4833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4833t⟩
theorem c4833t_closed : every (GhostNGram.checkLocal c4833M c4833S 1) c4833t.values = true := by
  decide +kernel
noncomputable def c4833 : VerifiedNonhalting4 := ⟨c4833M,
  GhostNGram.check_neverHalts c4833M c4833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4833t_closed)⟩
noncomputable def c4834M : Machine 4 := unpackMachine4 2306275457
noncomputable def c4834t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03ccf3f3ccf320ccb332fcc8ccd03070c13ff00300ff33fcfff3ccd
noncomputable def c4834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4834t⟩
theorem c4834t_closed : every (GhostNGram.checkLocal c4834M c4834S 1) c4834t.values = true := by
  decide +kernel
noncomputable def c4834 : VerifiedNonhalting4 := ⟨c4834M,
  GhostNGram.check_neverHalts c4834M c4834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4834t_closed)⟩
noncomputable def c4835M : Machine 4 := unpackMachine4 3586275457
noncomputable def c4835tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfff0cffcf3ff00ffc30ff3c3fcc3ff003fc303f3c0fc0c3c00030003c300f0cc3c303fc
noncomputable def c4835tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0f3730cd00f37300d00037000d0c334c3c100f0703c100304fffcffff30001c0307c3c1
noncomputable def c4835tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212988) c4835tll c4835tlr
noncomputable def c4835trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcc8cf32f3cc80f3230ccbc332c3cc80332300cbc0323cf37c3cd0cf3733cdfcf370332
noncomputable def c4835trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf033f00cf3033cc00f3cfcff3f30033c33f30c3cf30f3300ccff32ffcc80033cc0cf33f3
noncomputable def c4835tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c4835trl c4835trr
noncomputable def c4835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c4835tl c4835tr
noncomputable def c4835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4835t⟩
theorem c4835tll_closed : every (GhostNGram.checkLocal c4835M c4835S 2) c4835tll.values = true := by
  decide +kernel
theorem c4835tlr_closed : every (GhostNGram.checkLocal c4835M c4835S 2) c4835tlr.values = true := by
  decide +kernel
theorem c4835tl_closed : every (GhostNGram.checkLocal c4835M c4835S 2) c4835tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212988) c4835tll c4835tlr (by decide +kernel) c4835tll_closed c4835tlr_closed
theorem c4835trl_closed : every (GhostNGram.checkLocal c4835M c4835S 2) c4835trl.values = true := by
  decide +kernel
theorem c4835trr_closed : every (GhostNGram.checkLocal c4835M c4835S 2) c4835trr.values = true := by
  decide +kernel
theorem c4835tr_closed : every (GhostNGram.checkLocal c4835M c4835S 2) c4835tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c4835trl c4835trr (by decide +kernel) c4835trl_closed c4835trr_closed
theorem c4835t_closed : every (GhostNGram.checkLocal c4835M c4835S 2) c4835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c4835tl c4835tr (by decide +kernel) c4835tl_closed c4835tr_closed
noncomputable def c4835 : VerifiedNonhalting4 := ⟨c4835M,
  GhostNGram.check_neverHalts c4835M c4835S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4835t_closed)⟩
noncomputable def c4836M : Machine 4 := unpackMachine4 8706275457
noncomputable def c4836t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c33233cc00f03040cd00c0c300ff0ccd
noncomputable def c4836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4836t⟩
theorem c4836t_closed : every (GhostNGram.checkLocal c4836M c4836S 1) c4836t.values = true := by
  decide +kernel
noncomputable def c4836 : VerifiedNonhalting4 := ⟨c4836M,
  GhostNGram.check_neverHalts c4836M c4836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4836t_closed)⟩
noncomputable def c4837M : Machine 4 := unpackMachine4 11266275457
noncomputable def c4837tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd0f37c0dfff00c13337cfc0ff3cf000c0cf033f0ffc
noncomputable def c4837tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33fcf3f0cccf3c03cf32fccbc32ff34c320ccb033
noncomputable def c4837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c4837tl c4837tr
noncomputable def c4837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4837t⟩
theorem c4837tl_closed : every (GhostNGram.checkLocal c4837M c4837S 1) c4837tl.values = true := by
  decide +kernel
theorem c4837tr_closed : every (GhostNGram.checkLocal c4837M c4837S 1) c4837tr.values = true := by
  decide +kernel
theorem c4837t_closed : every (GhostNGram.checkLocal c4837M c4837S 1) c4837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c4837tl c4837tr (by decide +kernel) c4837tl_closed c4837tr_closed
noncomputable def c4837 : VerifiedNonhalting4 := ⟨c4837M,
  GhostNGram.check_neverHalts c4837M c4837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4837t_closed)⟩
noncomputable def c4838M : Machine 4 := unpackMachine4 12546275457
noncomputable def c4838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f343323334c0d3c343cd03040fc0ff0cf000c00f03fc03c1
noncomputable def c4838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf033f00fcc3f0cfcfcf0f333cf33330cc3333cccff3
noncomputable def c4838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c4838tl c4838tr
noncomputable def c4838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4838t⟩
theorem c4838tl_closed : every (GhostNGram.checkLocal c4838M c4838S 1) c4838tl.values = true := by
  decide +kernel
theorem c4838tr_closed : every (GhostNGram.checkLocal c4838M c4838S 1) c4838tr.values = true := by
  decide +kernel
theorem c4838t_closed : every (GhostNGram.checkLocal c4838M c4838S 1) c4838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c4838tl c4838tr (by decide +kernel) c4838tl_closed c4838tr_closed
noncomputable def c4838 : VerifiedNonhalting4 := ⟨c4838M,
  GhostNGram.check_neverHalts c4838M c4838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4838t_closed)⟩
noncomputable def c4839M : Machine 4 := unpackMachine4 15106275457
noncomputable def c4839tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3340c1c3040cdcff0ffc00c0c300ff3ffc
noncomputable def c4839tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f33cfcf300fcf32f334332cccbf32
noncomputable def c4839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4839tl c4839tr
noncomputable def c4839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4839t⟩
theorem c4839tl_closed : every (GhostNGram.checkLocal c4839M c4839S 1) c4839tl.values = true := by
  decide +kernel
theorem c4839tr_closed : every (GhostNGram.checkLocal c4839M c4839S 1) c4839tr.values = true := by
  decide +kernel
theorem c4839t_closed : every (GhostNGram.checkLocal c4839M c4839S 1) c4839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4839tl c4839tr (by decide +kernel) c4839tl_closed c4839tr_closed
noncomputable def c4839 : VerifiedNonhalting4 := ⟨c4839M,
  GhostNGram.check_neverHalts c4839M c4839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4839t_closed)⟩
noncomputable def c4840M : Machine 4 := unpackMachine4 18946275457
noncomputable def c4840tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cfcf3f00fc00c0cf0f3c30fc
noncomputable def c4840tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf337c0d33370c13ff3ffc0304c0d
noncomputable def c4840tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c4840tll c4840tlr
noncomputable def c4840tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3f03ffcf3f0cccf3c0ff0333ccbf320ccb3cd3f37fcdccc8c33
noncomputable def c4840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c4840tl c4840tr
noncomputable def c4840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4840t⟩
theorem c4840tll_closed : every (GhostNGram.checkLocal c4840M c4840S 1) c4840tll.values = true := by
  decide +kernel
theorem c4840tlr_closed : every (GhostNGram.checkLocal c4840M c4840S 1) c4840tlr.values = true := by
  decide +kernel
theorem c4840tl_closed : every (GhostNGram.checkLocal c4840M c4840S 1) c4840tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c4840tll c4840tlr (by decide +kernel) c4840tll_closed c4840tlr_closed
theorem c4840tr_closed : every (GhostNGram.checkLocal c4840M c4840S 1) c4840tr.values = true := by
  decide +kernel
theorem c4840t_closed : every (GhostNGram.checkLocal c4840M c4840S 1) c4840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c4840tl c4840tr (by decide +kernel) c4840tl_closed c4840tr_closed
noncomputable def c4840 : VerifiedNonhalting4 := ⟨c4840M,
  GhostNGram.check_neverHalts c4840M c4840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4840t_closed)⟩
noncomputable def c4841M : Machine 4 := unpackMachine4 21506275457
noncomputable def c4841tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd03043c13334ff000c0cf00fc03fc
noncomputable def c4841tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f0cc8cf33fcc0ff
noncomputable def c4841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c4841tl c4841tr
noncomputable def c4841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4841t⟩
theorem c4841tl_closed : every (GhostNGram.checkLocal c4841M c4841S 1) c4841tl.values = true := by
  decide +kernel
theorem c4841tr_closed : every (GhostNGram.checkLocal c4841M c4841S 1) c4841tr.values = true := by
  decide +kernel
theorem c4841t_closed : every (GhostNGram.checkLocal c4841M c4841S 1) c4841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c4841tl c4841tr (by decide +kernel) c4841tl_closed c4841tr_closed
noncomputable def c4841 : VerifiedNonhalting4 := ⟨c4841M,
  GhostNGram.check_neverHalts c4841M c4841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4841t_closed)⟩
noncomputable def c4842M : Machine 4 := unpackMachine4 25346275457
noncomputable def c4842t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x303f0cc8cf303040300ff0ccd
noncomputable def c4842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4842t⟩
theorem c4842t_closed : every (GhostNGram.checkLocal c4842M c4842S 1) c4842t.values = true := by
  decide +kernel
noncomputable def c4842 : VerifiedNonhalting4 := ⟨c4842M,
  GhostNGram.check_neverHalts c4842M c4842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4842t_closed)⟩
noncomputable def c4843M : Machine 4 := unpackMachine4 4866315457
noncomputable def c4843tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c8ccdc304c0df3373fc3ff30fc00c00fc0ff00c1
noncomputable def c4843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330f3c3cc0f003f00f0c3cc3333cc0f2ccc8f32c3cbcf3
noncomputable def c4843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4843tl c4843tr
noncomputable def c4843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4843t⟩
theorem c4843tl_closed : every (GhostNGram.checkLocal c4843M c4843S 1) c4843tl.values = true := by
  decide +kernel
theorem c4843tr_closed : every (GhostNGram.checkLocal c4843M c4843S 1) c4843tr.values = true := by
  decide +kernel
theorem c4843t_closed : every (GhostNGram.checkLocal c4843M c4843S 1) c4843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4843tl c4843tr (by decide +kernel) c4843tl_closed c4843tr_closed
noncomputable def c4843 : VerifiedNonhalting4 := ⟨c4843M,
  GhostNGram.check_neverHalts c4843M c4843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4843t_closed)⟩
noncomputable def c4844M : Machine 4 := unpackMachine4 17666315457
noncomputable def c4844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f30ffc3ff0cc33233c8cf333340c1f037cfc00c0cfc0ff3c32
noncomputable def c4844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4844t⟩
theorem c4844t_closed : every (GhostNGram.checkLocal c4844M c4844S 1) c4844t.values = true := by
  decide +kernel
noncomputable def c4844 : VerifiedNonhalting4 := ⟨c4844M,
  GhostNGram.check_neverHalts c4844M c4844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4844t_closed)⟩
noncomputable def c4845M : Machine 4 := unpackMachine4 1035931457
noncomputable def c4845tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3070c13ff3ffcf0070fc0ff3c3c00c3c3003f33fc
noncomputable def c4845tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3303bc0e30cf3323ccb03233f7cfd0ccbf32
noncomputable def c4845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c4845tl c4845tr
noncomputable def c4845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4845t⟩
theorem c4845tl_closed : every (GhostNGram.checkLocal c4845M c4845S 1) c4845tl.values = true := by
  decide +kernel
theorem c4845tr_closed : every (GhostNGram.checkLocal c4845M c4845S 1) c4845tr.values = true := by
  decide +kernel
theorem c4845t_closed : every (GhostNGram.checkLocal c4845M c4845S 1) c4845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c4845tl c4845tr (by decide +kernel) c4845tl_closed c4845tr_closed
noncomputable def c4845 : VerifiedNonhalting4 := ⟨c4845M,
  GhostNGram.check_neverHalts c4845M c4845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4845t_closed)⟩
noncomputable def c4846M : Machine 4 := unpackMachine4 1067931457
noncomputable def c4846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3043fcf004cfc00c3c30f0f3cfc
noncomputable def c4846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cfc3ef0cc33233f7cfdf0c8c3e
noncomputable def c4846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c4846tl c4846tr
noncomputable def c4846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4846t⟩
theorem c4846tl_closed : every (GhostNGram.checkLocal c4846M c4846S 1) c4846tl.values = true := by
  decide +kernel
theorem c4846tr_closed : every (GhostNGram.checkLocal c4846M c4846S 1) c4846tr.values = true := by
  decide +kernel
theorem c4846t_closed : every (GhostNGram.checkLocal c4846M c4846S 1) c4846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c4846tl c4846tr (by decide +kernel) c4846tl_closed c4846tr_closed
noncomputable def c4846 : VerifiedNonhalting4 := ⟨c4846M,
  GhostNGram.check_neverHalts c4846M c4846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4846t_closed)⟩
noncomputable def c4847M : Machine 4 := unpackMachine4 1035939457
noncomputable def c4847tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3df0040c1c3073fc3ff30fc00c00fc0ff3ffc
noncomputable def c4847tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccc0ef038c33ccc8f32f3f70320ccbf32
noncomputable def c4847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4847tl c4847tr
noncomputable def c4847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4847t⟩
theorem c4847tl_closed : every (GhostNGram.checkLocal c4847M c4847S 1) c4847tl.values = true := by
  decide +kernel
theorem c4847tr_closed : every (GhostNGram.checkLocal c4847M c4847S 1) c4847tr.values = true := by
  decide +kernel
theorem c4847t_closed : every (GhostNGram.checkLocal c4847M c4847S 1) c4847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4847tl c4847tr (by decide +kernel) c4847tl_closed c4847tr_closed
noncomputable def c4847 : VerifiedNonhalting4 := ⟨c4847M,
  GhostNGram.check_neverHalts c4847M c4847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4847t_closed)⟩
noncomputable def c4848M : Machine 4 := unpackMachine4 1067939457
noncomputable def c4848t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccf330fbc320ccbc3ef0f7c010307cfc00c0cfc0ff0cfd
noncomputable def c4848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4848t⟩
theorem c4848t_closed : every (GhostNGram.checkLocal c4848M c4848S 1) c4848t.values = true := by
  decide +kernel
noncomputable def c4848 : VerifiedNonhalting4 := ⟨c4848M,
  GhostNGram.check_neverHalts c4848M c4848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4848t_closed)⟩
noncomputable def c4849M : Machine 4 := unpackMachine4 1029547457
noncomputable def c4849tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff33fcc3f0cfcf3f03f0cfc00f000c3030c3c303c
noncomputable def c4849tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc130f43c1cf04fc1c304cc1fff0c010307cc1
noncomputable def c4849tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c4849tll c4849tlr
noncomputable def c4849trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xec03b3323ccbf32fff7c3233f7cfd3ff4332
noncomputable def c4849trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfc3333cfcf3fc3bcce0c3b30e3c3bfce
noncomputable def c4849tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c4849trl c4849trr
noncomputable def c4849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c4849tl c4849tr
noncomputable def c4849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4849t⟩
theorem c4849tll_closed : every (GhostNGram.checkLocal c4849M c4849S 1) c4849tll.values = true := by
  decide +kernel
theorem c4849tlr_closed : every (GhostNGram.checkLocal c4849M c4849S 1) c4849tlr.values = true := by
  decide +kernel
theorem c4849tl_closed : every (GhostNGram.checkLocal c4849M c4849S 1) c4849tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c4849tll c4849tlr (by decide +kernel) c4849tll_closed c4849tlr_closed
theorem c4849trl_closed : every (GhostNGram.checkLocal c4849M c4849S 1) c4849trl.values = true := by
  decide +kernel
theorem c4849trr_closed : every (GhostNGram.checkLocal c4849M c4849S 1) c4849trr.values = true := by
  decide +kernel
theorem c4849tr_closed : every (GhostNGram.checkLocal c4849M c4849S 1) c4849tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c4849trl c4849trr (by decide +kernel) c4849trl_closed c4849trr_closed
theorem c4849t_closed : every (GhostNGram.checkLocal c4849M c4849S 1) c4849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c4849tl c4849tr (by decide +kernel) c4849tl_closed c4849tr_closed
noncomputable def c4849 : VerifiedNonhalting4 := ⟨c4849M,
  GhostNGram.check_neverHalts c4849M c4849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4849t_closed)⟩
noncomputable def c4850M : Machine 4 := unpackMachine4 1032747457
noncomputable def c4850t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccf30cc8c32f0cbc0ef0f70010307cfc00c0cfc0ff0cfd
noncomputable def c4850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4850t⟩
theorem c4850t_closed : every (GhostNGram.checkLocal c4850M c4850S 1) c4850t.values = true := by
  decide +kernel
noncomputable def c4850 : VerifiedNonhalting4 := ⟨c4850M,
  GhostNGram.check_neverHalts c4850M c4850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4850t_closed)⟩
noncomputable def c4851M : Machine 4 := unpackMachine4 1035947457
noncomputable def c4851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f40c13ff3ffcc307cfc0ff30fc00c00fc33f33fc
noncomputable def c4851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3f038c33f0cf3323ccbc32f3f70320ccbf32
noncomputable def c4851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4851tl c4851tr
noncomputable def c4851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4851t⟩
theorem c4851tl_closed : every (GhostNGram.checkLocal c4851M c4851S 1) c4851tl.values = true := by
  decide +kernel
theorem c4851tr_closed : every (GhostNGram.checkLocal c4851M c4851S 1) c4851tr.values = true := by
  decide +kernel
theorem c4851t_closed : every (GhostNGram.checkLocal c4851M c4851S 1) c4851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4851tl c4851tr (by decide +kernel) c4851tl_closed c4851tr_closed
noncomputable def c4851 : VerifiedNonhalting4 := ⟨c4851M,
  GhostNGram.check_neverHalts c4851M c4851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4851t_closed)⟩
noncomputable def c4852M : Machine 4 := unpackMachine4 1045547457
noncomputable def c4852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0e33cc00e33f43323038c01f004c3c00c003c0ff00c1
noncomputable def c4852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4852t⟩
theorem c4852t_closed : every (GhostNGram.checkLocal c4852M c4852S 1) c4852t.values = true := by
  decide +kernel
noncomputable def c4852 : VerifiedNonhalting4 := ⟨c4852M,
  GhostNGram.check_neverHalts c4852M c4852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4852t_closed)⟩
noncomputable def c4853M : Machine 4 := unpackMachine4 1048747457
noncomputable def c4853t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333cc33233f7c32f0380c130f7cfc00c0cfc0ff3c3d
noncomputable def c4853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4853t⟩
theorem c4853t_closed : every (GhostNGram.checkLocal c4853M c4853S 1) c4853t.values = true := by
  decide +kernel
noncomputable def c4853 : VerifiedNonhalting4 := ⟨c4853M,
  GhostNGram.check_neverHalts c4853M c4853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4853t_closed)⟩
noncomputable def c4854M : Machine 4 := unpackMachine4 1051947457
noncomputable def c4854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd0304c3df0f7cfc00c00fc33f03fc
noncomputable def c4854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccc33f0ccc0ef0c8332003bc0e
noncomputable def c4854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c4854tl c4854tr
noncomputable def c4854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4854t⟩
theorem c4854tl_closed : every (GhostNGram.checkLocal c4854M c4854S 1) c4854tl.values = true := by
  decide +kernel
theorem c4854tr_closed : every (GhostNGram.checkLocal c4854M c4854S 1) c4854tr.values = true := by
  decide +kernel
theorem c4854t_closed : every (GhostNGram.checkLocal c4854M c4854S 1) c4854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c4854tl c4854tr (by decide +kernel) c4854tl_closed c4854tr_closed
noncomputable def c4854 : VerifiedNonhalting4 := ⟨c4854M,
  GhostNGram.check_neverHalts c4854M c4854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4854t_closed)⟩
noncomputable def c4855M : Machine 4 := unpackMachine4 1061547457
noncomputable def c4855t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3f3f4332f0f80c100c3c300ff0cfd
noncomputable def c4855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4855t⟩
theorem c4855t_closed : every (GhostNGram.checkLocal c4855M c4855S 1) c4855t.values = true := by
  decide +kernel
noncomputable def c4855 : VerifiedNonhalting4 := ⟨c4855M,
  GhostNGram.check_neverHalts c4855M c4855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4855t_closed)⟩
noncomputable def c4856M : Machine 4 := unpackMachine4 1064747457
noncomputable def c4856t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30cc8c3ef0f80c100c03fcf004cfd
noncomputable def c4856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4856t⟩
theorem c4856t_closed : every (GhostNGram.checkLocal c4856M c4856S 1) c4856t.values = true := by
  decide +kernel
noncomputable def c4856 : VerifiedNonhalting4 := ⟨c4856M,
  GhostNGram.check_neverHalts c4856M c4856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4856t_closed)⟩
noncomputable def c4857M : Machine 4 := unpackMachine4 1067947457
noncomputable def c4857t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccf3f0c8332f0f80c1f0f7cfc00c0cfc0ff0cfd
noncomputable def c4857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4857t⟩
theorem c4857t_closed : every (GhostNGram.checkLocal c4857M c4857S 1) c4857t.values = true := by
  decide +kernel
noncomputable def c4857 : VerifiedNonhalting4 := ⟨c4857M,
  GhostNGram.check_neverHalts c4857M c4857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4857t_closed)⟩
noncomputable def c4858M : Machine 4 := unpackMachine4 1071147457
noncomputable def c4858t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccf3f0c8332f0f80c1f0f7cfc00c0cfc0ff0cfd
noncomputable def c4858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4858t⟩
theorem c4858t_closed : every (GhostNGram.checkLocal c4858M c4858S 1) c4858t.values = true := by
  decide +kernel
noncomputable def c4858 : VerifiedNonhalting4 := ⟨c4858M,
  GhostNGram.check_neverHalts c4858M c4858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4858t_closed)⟩
noncomputable def c4859M : Machine 4 := unpackMachine4 1077547457
noncomputable def c4859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccf3f0c8332f0f80c1f0f7cfc00c0cfc0ff0cfd
noncomputable def c4859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4859t⟩
theorem c4859t_closed : every (GhostNGram.checkLocal c4859M c4859S 1) c4859t.values = true := by
  decide +kernel
noncomputable def c4859 : VerifiedNonhalting4 := ⟨c4859M,
  GhostNGram.check_neverHalts c4859M c4859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4859t_closed)⟩
noncomputable def c4860M : Machine 4 := unpackMachine4 1080747457
noncomputable def c4860t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30ccbc3e03040300ff0cfd
noncomputable def c4860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4860t⟩
theorem c4860t_closed : every (GhostNGram.checkLocal c4860M c4860S 1) c4860t.values = true := by
  decide +kernel
noncomputable def c4860 : VerifiedNonhalting4 := ⟨c4860M,
  GhostNGram.check_neverHalts c4860M c4860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4860t_closed)⟩
noncomputable def c4861M : Machine 4 := unpackMachine4 4866355457
noncomputable def c4861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304c3d3ff3ffc0307cfc0ff30fc00c00fc33f33fc
noncomputable def c4861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfc0f30cfc3333cf3323ccb03233f7cfd0ccbf32
noncomputable def c4861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c4861tl c4861tr
noncomputable def c4861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4861t⟩
theorem c4861tl_closed : every (GhostNGram.checkLocal c4861M c4861S 1) c4861tl.values = true := by
  decide +kernel
theorem c4861tr_closed : every (GhostNGram.checkLocal c4861M c4861S 1) c4861tr.values = true := by
  decide +kernel
theorem c4861t_closed : every (GhostNGram.checkLocal c4861M c4861S 1) c4861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c4861tl c4861tr (by decide +kernel) c4861tl_closed c4861tr_closed
noncomputable def c4861 : VerifiedNonhalting4 := ⟨c4861M,
  GhostNGram.check_neverHalts c4861M c4861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4861t_closed)⟩
noncomputable def c4862M : Machine 4 := unpackMachine4 12546355457
noncomputable def c4862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333f4ffd0cc80c100c00f00ff03c1
noncomputable def c4862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0f3fcc00f303cf0f
noncomputable def c4862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c4862tl c4862tr
noncomputable def c4862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4862t⟩
theorem c4862tl_closed : every (GhostNGram.checkLocal c4862M c4862S 1) c4862tl.values = true := by
  decide +kernel
theorem c4862tr_closed : every (GhostNGram.checkLocal c4862M c4862S 1) c4862tr.values = true := by
  decide +kernel
theorem c4862t_closed : every (GhostNGram.checkLocal c4862M c4862S 1) c4862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c4862tl c4862tr (by decide +kernel) c4862tl_closed c4862tr_closed
noncomputable def c4862 : VerifiedNonhalting4 := ⟨c4862M,
  GhostNGram.check_neverHalts c4862M c4862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4862t_closed)⟩
noncomputable def c4863M : Machine 4 := unpackMachine4 15106355457
noncomputable def c4863t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff3f433233cc0c100c3c300ff0cfd
noncomputable def c4863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4863t⟩
theorem c4863t_closed : every (GhostNGram.checkLocal c4863M c4863S 1) c4863t.values = true := by
  decide +kernel
noncomputable def c4863 : VerifiedNonhalting4 := ⟨c4863M,
  GhostNGram.check_neverHalts c4863M c4863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4863t_closed)⟩
noncomputable def c4864M : Machine 4 := unpackMachine4 17666355457
noncomputable def c4864t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfc3ff0c8332f0cc0c1f0f7cfc00c0cfc0ff0cfd
noncomputable def c4864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4864t⟩
theorem c4864t_closed : every (GhostNGram.checkLocal c4864M c4864S 1) c4864t.values = true := by
  decide +kernel
noncomputable def c4864 : VerifiedNonhalting4 := ⟨c4864M,
  GhostNGram.check_neverHalts c4864M c4864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4864t_closed)⟩
noncomputable def c4865M : Machine 4 := unpackMachine4 25346355457
noncomputable def c4865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8cfd3ff40c100c03f00ff03c1
noncomputable def c4865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0fccff3f0ffcff
noncomputable def c4865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c4865tl c4865tr
noncomputable def c4865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4865t⟩
theorem c4865tl_closed : every (GhostNGram.checkLocal c4865M c4865S 1) c4865tl.values = true := by
  decide +kernel
theorem c4865tr_closed : every (GhostNGram.checkLocal c4865M c4865S 1) c4865tr.values = true := by
  decide +kernel
theorem c4865t_closed : every (GhostNGram.checkLocal c4865M c4865S 1) c4865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c4865tl c4865tr (by decide +kernel) c4865tl_closed c4865tr_closed
noncomputable def c4865 : VerifiedNonhalting4 := ⟨c4865M,
  GhostNGram.check_neverHalts c4865M c4865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4865t_closed)⟩
noncomputable def c4866M : Machine 4 := unpackMachine4 1035987457
noncomputable def c4866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3333cc0ce0cc800e0f38c3d33f43fc00c00fc0304032
noncomputable def c4866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c4866t⟩
theorem c4866t_closed : every (GhostNGram.checkLocal c4866M c4866S 1) c4866t.values = true := by
  decide +kernel
noncomputable def c4866 : VerifiedNonhalting4 := ⟨c4866M,
  GhostNGram.check_neverHalts c4866M c4866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4866t_closed)⟩
noncomputable def c4867M : Machine 4 := unpackMachine4 1061587457
noncomputable def c4867tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7c010307c3d33f3cfc00c3c30f0f03fc
noncomputable def c4867tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30ff8ffefff8cfe0cc8c3ef0fbcfe
noncomputable def c4867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4867tl c4867tr
noncomputable def c4867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4867t⟩
theorem c4867tl_closed : every (GhostNGram.checkLocal c4867M c4867S 1) c4867tl.values = true := by
  decide +kernel
theorem c4867tr_closed : every (GhostNGram.checkLocal c4867M c4867S 1) c4867tr.values = true := by
  decide +kernel
theorem c4867t_closed : every (GhostNGram.checkLocal c4867M c4867S 1) c4867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4867tl c4867tr (by decide +kernel) c4867tl_closed c4867tr_closed
noncomputable def c4867 : VerifiedNonhalting4 := ⟨c4867M,
  GhostNGram.check_neverHalts c4867M c4867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4867t_closed)⟩
noncomputable def c4868M : Machine 4 := unpackMachine4 1067987457
noncomputable def c4868t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf30ffbc3333f8332f0fbcfe33f40c1f0f7cfc00c0cfc0ff3c32
noncomputable def c4868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4868t⟩
theorem c4868t_closed : every (GhostNGram.checkLocal c4868M c4868S 1) c4868t.values = true := by
  decide +kernel
noncomputable def c4868 : VerifiedNonhalting4 := ⟨c4868M,
  GhostNGram.check_neverHalts c4868M c4868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4868t_closed)⟩
noncomputable def c4869M : Machine 4 := unpackMachine4 1029443477
noncomputable def c4869tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f303cc3f0cfcc3c03f000c303003c33f0
noncomputable def c4869tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f07cc10f073c103070c1cff0ffcfff0cc1
noncomputable def c4869tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c4869tll c4869tlr
noncomputable def c4869trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3bc0e0c3b30e3ccbf3230c8332ccc8c0e
noncomputable def c4869trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcffce333bcce3f3bc33
noncomputable def c4869tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c4869trl c4869trr
noncomputable def c4869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c4869tl c4869tr
noncomputable def c4869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4869t⟩
theorem c4869tll_closed : every (GhostNGram.checkLocal c4869M c4869S 1) c4869tll.values = true := by
  decide +kernel
theorem c4869tlr_closed : every (GhostNGram.checkLocal c4869M c4869S 1) c4869tlr.values = true := by
  decide +kernel
theorem c4869tl_closed : every (GhostNGram.checkLocal c4869M c4869S 1) c4869tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c4869tll c4869tlr (by decide +kernel) c4869tll_closed c4869tlr_closed
theorem c4869trl_closed : every (GhostNGram.checkLocal c4869M c4869S 1) c4869trl.values = true := by
  decide +kernel
theorem c4869trr_closed : every (GhostNGram.checkLocal c4869M c4869S 1) c4869trr.values = true := by
  decide +kernel
theorem c4869tr_closed : every (GhostNGram.checkLocal c4869M c4869S 1) c4869tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c4869trl c4869trr (by decide +kernel) c4869trl_closed c4869trr_closed
theorem c4869t_closed : every (GhostNGram.checkLocal c4869M c4869S 1) c4869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c4869tl c4869tr (by decide +kernel) c4869tl_closed c4869tr_closed
noncomputable def c4869 : VerifiedNonhalting4 := ⟨c4869M,
  GhostNGram.check_neverHalts c4869M c4869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4869t_closed)⟩
noncomputable def c4870M : Machine 4 := unpackMachine4 1032651477
noncomputable def c4870t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfcce33cff32ccc8f32333b00d03070c13ff00300ff33fcfff0332
noncomputable def c4870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4870t⟩
theorem c4870t_closed : every (GhostNGram.checkLocal c4870M c4870S 1) c4870t.values = true := by
  decide +kernel
noncomputable def c4870 : VerifiedNonhalting4 := ⟨c4870M,
  GhostNGram.check_neverHalts c4870M c4870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4870t_closed)⟩
noncomputable def c4871M : Machine 4 := unpackMachine4 1032667477
noncomputable def c4871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0340320307ffcc0070c1cff3cfc0ff30fc00c00fc33f0ffc
noncomputable def c4871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3ccc33333bccef0cff32303b332f0c83323ccbc0e
noncomputable def c4871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c4871tl c4871tr
noncomputable def c4871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4871t⟩
theorem c4871tl_closed : every (GhostNGram.checkLocal c4871M c4871S 1) c4871tl.values = true := by
  decide +kernel
theorem c4871tr_closed : every (GhostNGram.checkLocal c4871M c4871S 1) c4871tr.values = true := by
  decide +kernel
theorem c4871t_closed : every (GhostNGram.checkLocal c4871M c4871S 1) c4871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c4871tl c4871tr (by decide +kernel) c4871tl_closed c4871tr_closed
noncomputable def c4871 : VerifiedNonhalting4 := ⟨c4871M,
  GhostNGram.check_neverHalts c4871M c4871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4871t_closed)⟩
noncomputable def c4872M : Machine 4 := unpackMachine4 1032691477
noncomputable def c4872t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcce33cf30d03343320ff00c100c0c300cc300d
noncomputable def c4872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4872t⟩
theorem c4872t_closed : every (GhostNGram.checkLocal c4872M c4872S 1) c4872t.values = true := by
  decide +kernel
noncomputable def c4872 : VerifiedNonhalting4 := ⟨c4872M,
  GhostNGram.check_neverHalts c4872M c4872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4872t_closed)⟩
noncomputable def c4873M : Machine 4 := unpackMachine4 1032715477
noncomputable def c4873tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0370010307cfc00c00fc33f03fc
noncomputable def c4873tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccc33f0cfc0ef0c83323038cce
noncomputable def c4873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c4873tl c4873tr
noncomputable def c4873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4873t⟩
theorem c4873tl_closed : every (GhostNGram.checkLocal c4873M c4873S 1) c4873tl.values = true := by
  decide +kernel
theorem c4873tr_closed : every (GhostNGram.checkLocal c4873M c4873S 1) c4873tr.values = true := by
  decide +kernel
theorem c4873t_closed : every (GhostNGram.checkLocal c4873M c4873S 1) c4873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c4873tl c4873tr (by decide +kernel) c4873tl_closed c4873tr_closed
noncomputable def c4873 : VerifiedNonhalting4 := ⟨c4873M,
  GhostNGram.check_neverHalts c4873M c4873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4873t_closed)⟩
noncomputable def c4874M : Machine 4 := unpackMachine4 1032731477
noncomputable def c4874tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c1c0f70013ff3ffc0307cfc0ff0c3c00c0c3033f33fc
noncomputable def c4874tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cfccef038ccef0cf3323ccbc32c3f4c320ccbf32
noncomputable def c4874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c4874tl c4874tr
noncomputable def c4874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4874t⟩
theorem c4874tl_closed : every (GhostNGram.checkLocal c4874M c4874S 1) c4874tl.values = true := by
  decide +kernel
theorem c4874tr_closed : every (GhostNGram.checkLocal c4874M c4874S 1) c4874tr.values = true := by
  decide +kernel
theorem c4874t_closed : every (GhostNGram.checkLocal c4874M c4874S 1) c4874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c4874tl c4874tr (by decide +kernel) c4874tl_closed c4874tr_closed
noncomputable def c4874 : VerifiedNonhalting4 := ⟨c4874M,
  GhostNGram.check_neverHalts c4874M c4874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4874t_closed)⟩
noncomputable def c4875M : Machine 4 := unpackMachine4 1032747477
noncomputable def c4875tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c1c0f7ffcc0040c10ff33fc00c0cfcf3f0ffc
noncomputable def c4875tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccccef33bc333ccbf32f0c8332cccbc0e
noncomputable def c4875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c4875tl c4875tr
noncomputable def c4875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4875t⟩
theorem c4875tl_closed : every (GhostNGram.checkLocal c4875M c4875S 1) c4875tl.values = true := by
  decide +kernel
theorem c4875tr_closed : every (GhostNGram.checkLocal c4875M c4875S 1) c4875tr.values = true := by
  decide +kernel
theorem c4875t_closed : every (GhostNGram.checkLocal c4875M c4875S 1) c4875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c4875tl c4875tr (by decide +kernel) c4875tl_closed c4875tr_closed
noncomputable def c4875 : VerifiedNonhalting4 := ⟨c4875M,
  GhostNGram.check_neverHalts c4875M c4875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4875t_closed)⟩
noncomputable def c4876M : Machine 4 := unpackMachine4 1032755477
noncomputable def c4876tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c1c0f70013ff3ffc0307cfc0ff30fc00c00fc33f33fc
noncomputable def c4876tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3ccc33333bccef0cff32303b332f0c83323ccbc0e
noncomputable def c4876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c4876tl c4876tr
noncomputable def c4876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4876t⟩
theorem c4876tl_closed : every (GhostNGram.checkLocal c4876M c4876S 1) c4876tl.values = true := by
  decide +kernel
theorem c4876tr_closed : every (GhostNGram.checkLocal c4876M c4876S 1) c4876tr.values = true := by
  decide +kernel
theorem c4876t_closed : every (GhostNGram.checkLocal c4876M c4876S 1) c4876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c4876tl c4876tr (by decide +kernel) c4876tl_closed c4876tr_closed
noncomputable def c4876 : VerifiedNonhalting4 := ⟨c4876M,
  GhostNGram.check_neverHalts c4876M c4876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4876t_closed)⟩
noncomputable def c4877M : Machine 4 := unpackMachine4 1032795477
noncomputable def c4877t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30cc8cce03040300ff303d
noncomputable def c4877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4877t⟩
theorem c4877t_closed : every (GhostNGram.checkLocal c4877M c4877S 1) c4877t.values = true := by
  decide +kernel
noncomputable def c4877 : VerifiedNonhalting4 := ⟨c4877M,
  GhostNGram.check_neverHalts c4877M c4877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4877t_closed)⟩
noncomputable def c4878M : Machine 4 := unpackMachine4 1035843477
noncomputable def c4878tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cbffc03070c10ff33fc00c00fcc3f0ffc
noncomputable def c4878tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cfcce30cccf3c038c0eccc8f32fcc8cce
noncomputable def c4878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4878tl c4878tr
noncomputable def c4878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4878t⟩
theorem c4878tl_closed : every (GhostNGram.checkLocal c4878M c4878S 1) c4878tl.values = true := by
  decide +kernel
theorem c4878tr_closed : every (GhostNGram.checkLocal c4878M c4878S 1) c4878tr.values = true := by
  decide +kernel
theorem c4878t_closed : every (GhostNGram.checkLocal c4878M c4878S 1) c4878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4878tl c4878tr (by decide +kernel) c4878tl_closed c4878tr_closed
noncomputable def c4878 : VerifiedNonhalting4 := ⟨c4878M,
  GhostNGram.check_neverHalts c4878M c4878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4878t_closed)⟩
noncomputable def c4879M : Machine 4 := unpackMachine4 2319043477
noncomputable def c4879t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03ccf3f3cccce3ccbf32f33833203070c13ff00300ff33fcfff3332
noncomputable def c4879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4879t⟩
theorem c4879t_closed : every (GhostNGram.checkLocal c4879M c4879S 1) c4879t.values = true := by
  decide +kernel
noncomputable def c4879 : VerifiedNonhalting4 := ⟨c4879M,
  GhostNGram.check_neverHalts c4879M c4879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4879t_closed)⟩
noncomputable def c4880M : Machine 4 := unpackMachine4 6159043477
noncomputable def c4880tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x1829144025d3d15c00001100974f4571160a44025d3d15c00045100974f4570001160000025d280000000000000c0000000000033d11c00000074f4cf4470000000025d3d330
noncomputable def c4880tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x29160a00974f4611829a28000025d6801160a00974f4610a45828000025d6829145100974f4571145144025d3d15c01160a00000975a1145828000025d68
noncomputable def c4880tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 19444039138136412) c4880tlll c4880tllr
noncomputable def c4880tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x45829a00025d78a4a45160000975e2945145800025d78a5829160000975e290000000000031004000000974f4c40100045800025d78a4045160000975e29
noncomputable def c4880tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x1145100025d60f800114400097583e60a45100025d60f8000044974f4d83e0000000000c41c08000001d3d31070200001100000360f9160a4400097583e
noncomputable def c4880tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 4672934335585) c4880tlrl c4880tlrr
noncomputable def c4880tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1244544358939873668) c4880tll c4880tlr
noncomputable def c4880trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x29145100975e5d89829144025d7976201145100975e5d89160a44025d7976245145100025d60f8000000025d50c4600001100975e5d88001144025d79762
noncomputable def c4880trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x70000033c4ca68a68000000903000458000000283c04582800000090301160a00975e85a8a45828025d7a16a45160a00975e85a9160a68000000903
noncomputable def c4880trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1244423137783158626) c4880trll c4880trlr
noncomputable def c4880trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x1145800000929dc000030000974f5360a45800000929dc045828000975a3f29160a000000689d145828000001a2760a68a000000689c001160025d3ca4f
noncomputable def c4880trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x4582a100025d3deca4515c000974f7b45145700025d3ded82915c000974f7b45145800000929dd160a68000024a7700045700025d3dec04515c000974f7b
noncomputable def c4880trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 740021903028275831) c4880trrl c4880trrr
noncomputable def c4880tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1964762255123) c4880trl c4880trr
noncomputable def c4880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 740019978892695614) c4880tl c4880tr
noncomputable def c4880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 4 6 0x25d25d3d300974f000009000003000000), (unpackWindows 18 4 6 0x45829a45145829145801145860a45800045845145129145101145160a45100045145829100001160a68a45160a29160a01160a000000), c4880t⟩
theorem c4880tlll_closed : every (GhostNGram.checkLocal c4880M c4880S 3) c4880tlll.values = true := by
  decide +kernel
theorem c4880tllr_closed : every (GhostNGram.checkLocal c4880M c4880S 3) c4880tllr.values = true := by
  decide +kernel
theorem c4880tll_closed : every (GhostNGram.checkLocal c4880M c4880S 3) c4880tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 19444039138136412) c4880tlll c4880tllr (by decide +kernel) c4880tlll_closed c4880tllr_closed
theorem c4880tlrl_closed : every (GhostNGram.checkLocal c4880M c4880S 3) c4880tlrl.values = true := by
  decide +kernel
theorem c4880tlrr_closed : every (GhostNGram.checkLocal c4880M c4880S 3) c4880tlrr.values = true := by
  decide +kernel
theorem c4880tlr_closed : every (GhostNGram.checkLocal c4880M c4880S 3) c4880tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 4672934335585) c4880tlrl c4880tlrr (by decide +kernel) c4880tlrl_closed c4880tlrr_closed
theorem c4880tl_closed : every (GhostNGram.checkLocal c4880M c4880S 3) c4880tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1244544358939873668) c4880tll c4880tlr (by decide +kernel) c4880tll_closed c4880tlr_closed
theorem c4880trll_closed : every (GhostNGram.checkLocal c4880M c4880S 3) c4880trll.values = true := by
  decide +kernel
theorem c4880trlr_closed : every (GhostNGram.checkLocal c4880M c4880S 3) c4880trlr.values = true := by
  decide +kernel
theorem c4880trl_closed : every (GhostNGram.checkLocal c4880M c4880S 3) c4880trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1244423137783158626) c4880trll c4880trlr (by decide +kernel) c4880trll_closed c4880trlr_closed
theorem c4880trrl_closed : every (GhostNGram.checkLocal c4880M c4880S 3) c4880trrl.values = true := by
  decide +kernel
theorem c4880trrr_closed : every (GhostNGram.checkLocal c4880M c4880S 3) c4880trrr.values = true := by
  decide +kernel
theorem c4880trr_closed : every (GhostNGram.checkLocal c4880M c4880S 3) c4880trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 740021903028275831) c4880trrl c4880trrr (by decide +kernel) c4880trrl_closed c4880trrr_closed
theorem c4880tr_closed : every (GhostNGram.checkLocal c4880M c4880S 3) c4880tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1964762255123) c4880trl c4880trr (by decide +kernel) c4880trl_closed c4880trr_closed
theorem c4880t_closed : every (GhostNGram.checkLocal c4880M c4880S 3) c4880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 740019978892695614) c4880tl c4880tr (by decide +kernel) c4880tl_closed c4880tr_closed
noncomputable def c4880 : VerifiedNonhalting4 := ⟨c4880M,
  GhostNGram.check_neverHalts c4880M c4880S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4880t_closed)⟩
noncomputable def c4881M : Machine 4 := unpackMachine4 9999043477
noncomputable def c4881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xe03043c10cc8c0100c00f00ff0f01
noncomputable def c4881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33ccf33f380330cccff3
noncomputable def c4881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c4881tl c4881tr
noncomputable def c4881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4881t⟩
theorem c4881tl_closed : every (GhostNGram.checkLocal c4881M c4881S 1) c4881tl.values = true := by
  decide +kernel
theorem c4881tr_closed : every (GhostNGram.checkLocal c4881M c4881S 1) c4881tr.values = true := by
  decide +kernel
theorem c4881t_closed : every (GhostNGram.checkLocal c4881M c4881S 1) c4881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c4881tl c4881tr (by decide +kernel) c4881tl_closed c4881tr_closed
noncomputable def c4881 : VerifiedNonhalting4 := ⟨c4881M,
  GhostNGram.check_neverHalts c4881M c4881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4881t_closed)⟩
noncomputable def c4882M : Machine 4 := unpackMachine4 22799043477
noncomputable def c4882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30e0f04fc10cc80c100c03f00ff0cc1
noncomputable def c4882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fc3f33f380f333ccff3
noncomputable def c4882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c4882tl c4882tr
noncomputable def c4882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4882t⟩
theorem c4882tl_closed : every (GhostNGram.checkLocal c4882M c4882S 1) c4882tl.values = true := by
  decide +kernel
theorem c4882tr_closed : every (GhostNGram.checkLocal c4882M c4882S 1) c4882tr.values = true := by
  decide +kernel
theorem c4882t_closed : every (GhostNGram.checkLocal c4882M c4882S 1) c4882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c4882tl c4882tr (by decide +kernel) c4882tl_closed c4882tr_closed
noncomputable def c4882 : VerifiedNonhalting4 := ⟨c4882M,
  GhostNGram.check_neverHalts c4882M c4882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4882t_closed)⟩
noncomputable def c4883M : Machine 4 := unpackMachine4 24079043477
noncomputable def c4883t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3338cf3c0fc33200c03fc0304cf2
noncomputable def c4883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4883t⟩
theorem c4883t_closed : every (GhostNGram.checkLocal c4883M c4883S 1) c4883t.values = true := by
  decide +kernel
noncomputable def c4883 : VerifiedNonhalting4 := ⟨c4883M,
  GhostNGram.check_neverHalts c4883M c4883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4883t_closed)⟩
noncomputable def c4884M : Machine 4 := unpackMachine4 25359043477
noncomputable def c4884t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x303f3338cf303040300ff0332
noncomputable def c4884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4884t⟩
theorem c4884t_closed : every (GhostNGram.checkLocal c4884M c4884S 1) c4884t.values = true := by
  decide +kernel
noncomputable def c4884 : VerifiedNonhalting4 := ⟨c4884M,
  GhostNGram.check_neverHalts c4884M c4884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4884t_closed)⟩
noncomputable def c4885M : Machine 4 := unpackMachine4 2325443477
noncomputable def c4885tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf3fc3c00cf03c3c000c3c030030f0fc3c
noncomputable def c4885tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc30400c13c304f3fcfccf003fc0cff3f3fc
noncomputable def c4885tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62268) c4885tll c4885tlr
noncomputable def c4885trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc3bf0f20cc3830f20ccc8f332fccc8f0f2
noncomputable def c4885trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc03ff0f33c03c30f30c338f0cefc338f0f3
noncomputable def c4885tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258830) c4885trl c4885trr
noncomputable def c4885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c4885tl c4885tr
noncomputable def c4885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c4885t⟩
theorem c4885tll_closed : every (GhostNGram.checkLocal c4885M c4885S 2) c4885tll.values = true := by
  decide +kernel
theorem c4885tlr_closed : every (GhostNGram.checkLocal c4885M c4885S 2) c4885tlr.values = true := by
  decide +kernel
theorem c4885tl_closed : every (GhostNGram.checkLocal c4885M c4885S 2) c4885tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62268) c4885tll c4885tlr (by decide +kernel) c4885tll_closed c4885tlr_closed
theorem c4885trl_closed : every (GhostNGram.checkLocal c4885M c4885S 2) c4885trl.values = true := by
  decide +kernel
theorem c4885trr_closed : every (GhostNGram.checkLocal c4885M c4885S 2) c4885trr.values = true := by
  decide +kernel
theorem c4885tr_closed : every (GhostNGram.checkLocal c4885M c4885S 2) c4885tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258830) c4885trl c4885trr (by decide +kernel) c4885trl_closed c4885trr_closed
theorem c4885t_closed : every (GhostNGram.checkLocal c4885M c4885S 2) c4885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c4885tl c4885tr (by decide +kernel) c4885tl_closed c4885tr_closed
noncomputable def c4885 : VerifiedNonhalting4 := ⟨c4885M,
  GhostNGram.check_neverHalts c4885M c4885S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4885t_closed)⟩
noncomputable def c4886M : Machine 4 := unpackMachine4 3605443477
noncomputable def c4886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f3f03fcc00433c00c0c3cf0f0cfc
noncomputable def c4886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc3333cfc0ef0c833233c8cce
noncomputable def c4886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c4886tl c4886tr
noncomputable def c4886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4886t⟩
theorem c4886tl_closed : every (GhostNGram.checkLocal c4886M c4886S 1) c4886tl.values = true := by
  decide +kernel
theorem c4886tr_closed : every (GhostNGram.checkLocal c4886M c4886S 1) c4886tr.values = true := by
  decide +kernel
theorem c4886t_closed : every (GhostNGram.checkLocal c4886M c4886S 1) c4886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c4886tl c4886tr (by decide +kernel) c4886tl_closed c4886tr_closed
noncomputable def c4886 : VerifiedNonhalting4 := ⟨c4886M,
  GhostNGram.check_neverHalts c4886M c4886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4886t_closed)⟩
noncomputable def c4887M : Machine 4 := unpackMachine4 4885443477
noncomputable def c4887tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c0cf333c3cf0c3c00c003cc0f3c3c
noncomputable def c4887tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304ffcfff03fcc3f0cfcf3f33fc
noncomputable def c4887tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c4887tll c4887tlr
noncomputable def c4887trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf23ccbf3233c8332c0c8c32f0cb332
noncomputable def c4887trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3f3ccc33f038ccef33bc33
noncomputable def c4887tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c4887trl c4887trr
noncomputable def c4887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c4887tl c4887tr
noncomputable def c4887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4887t⟩
theorem c4887tll_closed : every (GhostNGram.checkLocal c4887M c4887S 1) c4887tll.values = true := by
  decide +kernel
theorem c4887tlr_closed : every (GhostNGram.checkLocal c4887M c4887S 1) c4887tlr.values = true := by
  decide +kernel
theorem c4887tl_closed : every (GhostNGram.checkLocal c4887M c4887S 1) c4887tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c4887tll c4887tlr (by decide +kernel) c4887tll_closed c4887tlr_closed
theorem c4887trl_closed : every (GhostNGram.checkLocal c4887M c4887S 1) c4887trl.values = true := by
  decide +kernel
theorem c4887trr_closed : every (GhostNGram.checkLocal c4887M c4887S 1) c4887trr.values = true := by
  decide +kernel
theorem c4887tr_closed : every (GhostNGram.checkLocal c4887M c4887S 1) c4887tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c4887trl c4887trr (by decide +kernel) c4887trl_closed c4887trr_closed
theorem c4887t_closed : every (GhostNGram.checkLocal c4887M c4887S 1) c4887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c4887tl c4887tr (by decide +kernel) c4887tl_closed c4887tr_closed
noncomputable def c4887 : VerifiedNonhalting4 := ⟨c4887M,
  GhostNGram.check_neverHalts c4887M c4887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4887t_closed)⟩
noncomputable def c4888M : Machine 4 := unpackMachine4 11285443477
noncomputable def c4888tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc133f3cfc0ff3c3c00c003c30f033c
noncomputable def c4888tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f333bc3333ccc0ef0c833233cbc0e
noncomputable def c4888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c4888tl c4888tr
noncomputable def c4888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4888t⟩
theorem c4888tl_closed : every (GhostNGram.checkLocal c4888M c4888S 1) c4888tl.values = true := by
  decide +kernel
theorem c4888tr_closed : every (GhostNGram.checkLocal c4888M c4888S 1) c4888tr.values = true := by
  decide +kernel
theorem c4888t_closed : every (GhostNGram.checkLocal c4888M c4888S 1) c4888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c4888tl c4888tr (by decide +kernel) c4888tl_closed c4888tr_closed
noncomputable def c4888 : VerifiedNonhalting4 := ⟨c4888M,
  GhostNGram.check_neverHalts c4888M c4888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4888t_closed)⟩
noncomputable def c4889M : Machine 4 := unpackMachine4 12565443477
noncomputable def c4889tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333833233c8ff20ff00c100c00f00cf03c1
noncomputable def c4889tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf003cc0f00cccf33fcfc0f
noncomputable def c4889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c4889tl c4889tr
noncomputable def c4889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4889t⟩
theorem c4889tl_closed : every (GhostNGram.checkLocal c4889M c4889S 1) c4889tl.values = true := by
  decide +kernel
theorem c4889tr_closed : every (GhostNGram.checkLocal c4889M c4889S 1) c4889tr.values = true := by
  decide +kernel
theorem c4889t_closed : every (GhostNGram.checkLocal c4889M c4889S 1) c4889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c4889tl c4889tr (by decide +kernel) c4889tl_closed c4889tr_closed
noncomputable def c4889 : VerifiedNonhalting4 := ⟨c4889M,
  GhostNGram.check_neverHalts c4889M c4889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4889t_closed)⟩
noncomputable def c4890M : Machine 4 := unpackMachine4 16405443477
noncomputable def c4890tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307cfc0ff3c01f0f033c00c003c30f0cfc
noncomputable def c4890tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f333bc3333ccc0ef0c833233cbc0e
noncomputable def c4890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c4890tl c4890tr
noncomputable def c4890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4890t⟩
theorem c4890tl_closed : every (GhostNGram.checkLocal c4890M c4890S 1) c4890tl.values = true := by
  decide +kernel
theorem c4890tr_closed : every (GhostNGram.checkLocal c4890M c4890S 1) c4890tr.values = true := by
  decide +kernel
theorem c4890t_closed : every (GhostNGram.checkLocal c4890M c4890S 1) c4890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c4890tl c4890tr (by decide +kernel) c4890tl_closed c4890tr_closed
noncomputable def c4890 : VerifiedNonhalting4 := ⟨c4890M,
  GhostNGram.check_neverHalts c4890M c4890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4890t_closed)⟩
noncomputable def c4891M : Machine 4 := unpackMachine4 24085443477
noncomputable def c4891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33c8cce33cc0c100c033c0ff0332
noncomputable def c4891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4891t⟩
theorem c4891t_closed : every (GhostNGram.checkLocal c4891M c4891S 1) c4891t.values = true := by
  decide +kernel
noncomputable def c4891 : VerifiedNonhalting4 := ⟨c4891M,
  GhostNGram.check_neverHalts c4891M c4891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4891t_closed)⟩
noncomputable def c4892M : Machine 4 := unpackMachine4 25365443477
noncomputable def c4892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333833233c8ff20ff00c100c03f00cf03c1
noncomputable def c4892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f33cc3f33fcccff
noncomputable def c4892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c4892tl c4892tr
noncomputable def c4892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4892t⟩
theorem c4892tl_closed : every (GhostNGram.checkLocal c4892M c4892S 1) c4892tl.values = true := by
  decide +kernel
theorem c4892tr_closed : every (GhostNGram.checkLocal c4892M c4892S 1) c4892tr.values = true := by
  decide +kernel
theorem c4892t_closed : every (GhostNGram.checkLocal c4892M c4892S 1) c4892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c4892tl c4892tr (by decide +kernel) c4892tl_closed c4892tr_closed
noncomputable def c4892 : VerifiedNonhalting4 := ⟨c4892M,
  GhostNGram.check_neverHalts c4892M c4892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4892t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part138
