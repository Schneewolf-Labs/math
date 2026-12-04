import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part164
noncomputable def c334M : Machine 4 := unpackMachine4 713572977
noncomputable def c334t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30e033cc03320c0f4f03d030380331003c400cc000c0330c0c33030f1
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c334t⟩
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 2) c334t.values = true := by
  decide +kernel
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 729572977
noncomputable def c335tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30cccf330f0c00c00f030300cc
noncomputable def c335tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c7c31ff3003130c4f31
noncomputable def c335tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c335tll c335tlr
noncomputable def c335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccf0efc3800efff43320c3bcfdfcf4cfdf0f7ff100f4c3d3cf4ffd
noncomputable def c335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c335tl c335tr
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c335t⟩
theorem c335tll_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tll.values = true := by
  decide +kernel
theorem c335tlr_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tlr.values = true := by
  decide +kernel
theorem c335tl_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c335tll c335tlr (by decide +kernel) c335tll_closed c335tlr_closed
theorem c335tr_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tr.values = true := by
  decide +kernel
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c335tl c335tr (by decide +kernel) c335tl_closed c335tr_closed
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 745572977
noncomputable def c336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3103c4c31f0c4f310330ccc00c0c0c3c33ccc
noncomputable def c336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3e03cc03e0cf8f3e3cf7f3df3c4c3df0f4332
noncomputable def c336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c336tl c336tr
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c336t⟩
theorem c336tl_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tl.values = true := by
  decide +kernel
theorem c336tr_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tr.values = true := by
  decide +kernel
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c336tl c336tr (by decide +kernel) c336tl_closed c336tr_closed
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 751972977
noncomputable def c337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3030f0c0333cf000c3c30fcc3ff0
noncomputable def c337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300f8c333cccffd30f4f3d33f4332
noncomputable def c337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c337tl c337tr
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c337t⟩
theorem c337tl_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tl.values = true := by
  decide +kernel
theorem c337tr_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tr.values = true := by
  decide +kernel
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c337tl c337tr (by decide +kernel) c337tl_closed c337tr_closed
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 838372977
noncomputable def c338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c43f13f30ccc0f300f1cfc30f00fc333000c303003c00cc
noncomputable def c338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0e03ccc0efff43320c38cfdf3f4f3d30f7c3dfcf4ffd
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c338t⟩
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tl.values = true := by
  decide +kernel
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tr.values = true := by
  decide +kernel
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 870372977
noncomputable def c339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccc3e3cf8ffd3cf4cfd0cc80f103303ccf3c0030f0c3f30ffc0c3d
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c339t⟩
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  decide +kernel
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 873572977
noncomputable def c340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1fcc40f133c7ccc00c00cc3333c31
noncomputable def c340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30cf8f3efcf8332f0f4f3dfcf4c3e
noncomputable def c340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c340tl c340tr
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c340t⟩
theorem c340tl_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tl.values = true := by
  decide +kernel
theorem c340tr_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tr.values = true := by
  decide +kernel
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c340tl c340tr (by decide +kernel) c340tl_closed c340tr_closed
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 3459172977
noncomputable def c341tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33d0c0f7303d00fc4c0f1333c4c3f130f30cccc00f3000cc000c00cf03033000f1
noncomputable def c341tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3c0ccf033cc0f320fcc8330f00cc83cfdcf3f430fd03cf73f3dcc3f43332
noncomputable def c341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209725) c341tl c341tr
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c341t⟩
theorem c341tl_closed : every (GhostNGram.checkLocal c341M c341S 2) c341tl.values = true := by
  decide +kernel
theorem c341tr_closed : every (GhostNGram.checkLocal c341M c341S 2) c341tr.values = true := by
  decide +kernel
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 2) c341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209725) c341tl c341tr (by decide +kernel) c341tl_closed c341tr_closed
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 14979172977
noncomputable def c342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc0f330fcffd3cf4cfd0cc80f103303ccf3c0030f0c3f30ffc0c3d
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c342t⟩
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  decide +kernel
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 394373077
noncomputable def c343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc0ef03bc3df3c4c3dc00b0f1f3f00f1c3f0030c0c00fc33f0cf1
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c343t⟩
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  decide +kernel
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 714373077
noncomputable def c344tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff00fcc3f03fccfc0ff000c0c300fc3ff0
noncomputable def c344tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd3fc7ff130f43f1fff00f1c3c73f1
noncomputable def c344tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c344tll c344tlr
noncomputable def c344trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc038002c00800ecff4ffd33f7cfd0ff7ffd
noncomputable def c344trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf38fceff3bcce033b0ce33383ce
noncomputable def c344tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c344trl c344trr
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c344t⟩
theorem c344tll_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tll.values = true := by
  decide +kernel
theorem c344tlr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tlr.values = true := by
  decide +kernel
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c344tll c344tlr (by decide +kernel) c344tll_closed c344tlr_closed
theorem c344trl_closed : every (GhostNGram.checkLocal c344M c344S 1) c344trl.values = true := by
  decide +kernel
theorem c344trr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344trr.values = true := by
  decide +kernel
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c344trl c344trr (by decide +kernel) c344trl_closed c344trr_closed
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 1034373077
noncomputable def c345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c43f13ff3ffc03c70fc0ff30f000c00f003f33fc
noncomputable def c345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf338033c038c0e333bcfd0008c3d3fc7ff133f7002
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c345t⟩
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tl.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tr.values = true := by
  decide +kernel
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 523173077
noncomputable def c346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c00e303800330f400200c00fc03c7002
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c346t⟩
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  decide +kernel
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 1163173077
noncomputable def c347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30b0020c0b30230f4f3d00c00fc03c4002
noncomputable def c347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3300ccc330cccf0e0038c0e0c380ce
noncomputable def c347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c347tl c347tr
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c347t⟩
theorem c347tl_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tl.values = true := by
  decide +kernel
theorem c347tr_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tr.values = true := by
  decide +kernel
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c347tl c347tr (by decide +kernel) c347tl_closed c347tr_closed
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 459973077
noncomputable def c348tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcc3f33f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c348tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf73f13fc7ff103c70f1cff0ffcfff03f1
noncomputable def c348tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c348tll c348tlr
noncomputable def c348trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3bffd00cb0320ff73fd30f4cfdf3f4ffd
noncomputable def c348trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f3ce3f3bfce333bcce30380cec3383ce
noncomputable def c348tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c348trl c348trr
noncomputable def c348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c348tl c348tr
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c348t⟩
theorem c348tll_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tll.values = true := by
  decide +kernel
theorem c348tlr_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tlr.values = true := by
  decide +kernel
theorem c348tl_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c348tll c348tlr (by decide +kernel) c348tll_closed c348tlr_closed
theorem c348trl_closed : every (GhostNGram.checkLocal c348M c348S 1) c348trl.values = true := by
  decide +kernel
theorem c348trr_closed : every (GhostNGram.checkLocal c348M c348S 1) c348trr.values = true := by
  decide +kernel
theorem c348tr_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c348trl c348trr (by decide +kernel) c348trl_closed c348trr_closed
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c348tl c348tr (by decide +kernel) c348tl_closed c348tr_closed
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 715973077
noncomputable def c349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ccc0e333b03233f4032c03b0f1cff00f1c3f0030f0c00fc0ff0c3d
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c349t⟩
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  decide +kernel
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 1099973077
noncomputable def c350tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff30fc0ff33fc3fc3ff000c03f0cfc00fc
noncomputable def c350tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdffc4c3d03f73f103c70f10fc4ff1
noncomputable def c350tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c350tll c350tlr
noncomputable def c350trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300e00cb0320038ffdf3f43fdcff7ffd
noncomputable def c350trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33cf38fceff3bcce033b0ce33383ce
noncomputable def c350tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c350trl c350trr
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c350t⟩
theorem c350tll_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tll.values = true := by
  decide +kernel
theorem c350tlr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tlr.values = true := by
  decide +kernel
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c350tll c350tlr (by decide +kernel) c350tll_closed c350tlr_closed
theorem c350trl_closed : every (GhostNGram.checkLocal c350M c350S 1) c350trl.values = true := by
  decide +kernel
theorem c350trr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350trr.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c350trl c350trr (by decide +kernel) c350trl_closed c350trr_closed
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 524773077
noncomputable def c351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2c0c8332ccc8c3d00c00fc03c4f3d
noncomputable def c351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3030ccc30f0c30e0fcb3f23038f0e
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c351t⟩
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tl.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tr.values = true := by
  decide +kernel
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 1164773077
noncomputable def c352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cc3f30f38c0e03380f30fc8032c0c80f100c00fc30f400e
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c352t⟩
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  decide +kernel
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 205893077
noncomputable def c353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00cc0ef03bc3df3c4c3d000b0f1f3f00f1c3f0030c0c00fc33f0cf1
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c353t⟩
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  decide +kernel
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 4236933077
noncomputable def c354tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x78006ac0001edab6b024a90016aa892a56ab6aa1f095aadaa87c24005aaa000055a979492a4dab6aa000036ad180000000006000001aad18000000025e51f0936adaa8
noncomputable def c354tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x152502c97e484940b25f914f855a97e4849556a5f900f855a97e483e156a5f924a78016ac07c1e005ab024a7daadac07c1edab6b00007daadac07c1f6ab6b0152555a97e4
noncomputable def c354tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2518921435840) c354tlll c354tllr
noncomputable def c354tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x212555b56bd03e156d5af400055b56bd000b6ab523400000d56bd549556d5af4002800048d000a6ab5234000000328153e00b25f920f802c97e40001568ca04002b6ad48d
noncomputable def c354tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x152502d5cc984940b573254f855b5cc9849556d73240f855b5cc983e156d73254f802d56bd83e00b55af612502d56bd83e156d5af552502d56bd03e00b55af552555b5cc9
noncomputable def c354tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1441051399869) c354tlrl c354tlrr
noncomputable def c354tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66574915556) c354tll c354tlr
noncomputable def c354trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x79aad826929e6ab6099f0c80164d57c336ab53564ac80164d5001e000209a4acb6ad4d57c32dab53564ac9aad4d553e00b573260f802d5cc97c326ab53564acdaad4d5
noncomputable def c354trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1f091aad55692a4dab5559f0900065567c1e005a09a4a9000655692a46ab555a4a7daad8267c1f6ab6099f07b6ad826001edab609a4a7b6ad826001f6ab609a4a78016826
noncomputable def c354trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2132345018406) c354trll c354trlr
noncomputable def c354trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x20f800d5937549556d64dc0f800d5937549403564de12500d593753e003564dc0f8000030354940002c6e4a9001655692a56ab5559f095aad5567c24005955a1250000b1b
noncomputable def c354trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x53e00002d6e0f80000b5b83e00b564dd5250000b5b84940002d6e12502d593703e00b564de0f855b593703e156d64dd4f855b593754940b564dd4f802d5937
noncomputable def c354trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2277764716855) c354trrl c354trrr
noncomputable def c354tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2132777030998) c354trl c354trr
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66574965961) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x1605ab56d406adaad6d5a6ab40030000), (unpackWindows 11 3 5 0xf84a4a941f053e007c1f07c94f001f09295250000), c354t⟩
theorem c354tlll_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tlll.values = true := by
  decide +kernel
theorem c354tllr_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tllr.values = true := by
  decide +kernel
theorem c354tll_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2518921435840) c354tlll c354tllr (by decide +kernel) c354tlll_closed c354tllr_closed
theorem c354tlrl_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tlrl.values = true := by
  decide +kernel
theorem c354tlrr_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tlrr.values = true := by
  decide +kernel
theorem c354tlr_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1441051399869) c354tlrl c354tlrr (by decide +kernel) c354tlrl_closed c354tlrr_closed
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66574915556) c354tll c354tlr (by decide +kernel) c354tll_closed c354tlr_closed
theorem c354trll_closed : every (GhostNGram.checkLocal c354M c354S 2) c354trll.values = true := by
  decide +kernel
theorem c354trlr_closed : every (GhostNGram.checkLocal c354M c354S 2) c354trlr.values = true := by
  decide +kernel
theorem c354trl_closed : every (GhostNGram.checkLocal c354M c354S 2) c354trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2132345018406) c354trll c354trlr (by decide +kernel) c354trll_closed c354trlr_closed
theorem c354trrl_closed : every (GhostNGram.checkLocal c354M c354S 2) c354trrl.values = true := by
  decide +kernel
theorem c354trrr_closed : every (GhostNGram.checkLocal c354M c354S 2) c354trrr.values = true := by
  decide +kernel
theorem c354trr_closed : every (GhostNGram.checkLocal c354M c354S 2) c354trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2277764716855) c354trrl c354trrr (by decide +kernel) c354trrl_closed c354trrr_closed
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2132777030998) c354trl c354trr (by decide +kernel) c354trl_closed c354trr_closed
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 2) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66574965961) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 17036933077
noncomputable def c355tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26a9e6b9aa87c279ae6aa1f098016aa89aa76ae6aa1f09dab9aa800000025e5000055a9794000000006000001aad18000019ab46026a98016aa8
noncomputable def c355tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x54d40b57334002e6ad48d00000355af400057356bd0001568ca04002800048d001f6ae6b00007e6b9ac00000000ca040029aad48d
noncomputable def c355tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2013293248) c355tll c355tlr
noncomputable def c355trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26a9dab95567c276ae5558007e6ad8267c26001955a6a9801655603e15cd7334007800082603e00b573355355735ccd84d55cd73340079aad826
noncomputable def c355trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x84d55cd679d53502d59e784d40b5679d53557359e703e003566dc0f857359b77c279ae55580f8000030384d40002c6d5350000b5b
noncomputable def c355tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2656947639638) c355trl c355trr
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2281972784333) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x335cdab9002d5cd416a80d5cd5a6ab40030000), (unpackWindows 7 3 5 0xf84e6a981f0001f09a95350000), c355t⟩
theorem c355tll_closed : every (GhostNGram.checkLocal c355M c355S 2) c355tll.values = true := by
  decide +kernel
theorem c355tlr_closed : every (GhostNGram.checkLocal c355M c355S 2) c355tlr.values = true := by
  decide +kernel
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 2) c355tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2013293248) c355tll c355tlr (by decide +kernel) c355tll_closed c355tlr_closed
theorem c355trl_closed : every (GhostNGram.checkLocal c355M c355S 2) c355trl.values = true := by
  decide +kernel
theorem c355trr_closed : every (GhostNGram.checkLocal c355M c355S 2) c355trr.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 2) c355tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2656947639638) c355trl c355trr (by decide +kernel) c355trl_closed c355trr_closed
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 2) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2281972784333) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 525893077
noncomputable def c356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cc0230380f100c003c03f0c3d
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c356t⟩
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  decide +kernel
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 527493077
noncomputable def c357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300330c8c0e03c403003f0c3d
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c357t⟩
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  decide +kernel
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 8268933077
noncomputable def c358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f003300cc3d00c00fc03c4c0e
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c358t⟩
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  decide +kernel
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 1996933077
noncomputable def c359tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x5982560df6d184e000000000002d3140000007db44b4c50958e5400037db305935870000000c018256380000003000000000000000c00e54c1c0000003000135870000000c0000000037db44300
noncomputable def c359tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x4d66000037c96c2534d66d16d1858134d359b45b461604d35980df6d125b1825359b45b461600000130000df6d6182564c00037db580004d66d16d1858004d359b45b46160
noncomputable def c359tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1394288786031270744) c359tlll c359tllr
noncomputable def c359tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x59825600000b4e3134d34d16d12d3744d66097db44b4dd182563800000d57c6094d345b44b4dd004d34d16d12d37400001345b44b4dd166094d16d12d3740004d345b44b4dd094d34d16d12d374
noncomputable def c359tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x94d661f6d16d1250004d60000037c7495935800000df1d0135987db45b449400001437db44b0d0000007db4431404000014000000b0d6095a30000002c3563953000000df1d
noncomputable def c359tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 50433) c359tlrl c359tlrr
noncomputable def c359tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 670304069737761132) c359tll c359tlr
noncomputable def c359trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x2534d345b461756400134d16d185d596094d345b461756404d34d16d185d5960958e0037db455400004d16d185d595982560000038ce400000000df6d14d5982560037db453566094d16d185d59
noncomputable def c359trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x4c00000162e4d34dd6d16d12e1566097437db44b85256395000000303804d375b45b44b854d66097db4617564001375b45b44b856094dd6d16d12e1494d375b45b44b85
noncomputable def c359trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1390825934010473817) c359trll c359trlr
noncomputable def c359trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x135982400000d67e0000130df6d158b966094c37db4562e4d66090037db591894d34db45b4562e0004d36d16d158b982534db45b4562e0134d36d16d158b934d34db45b4562e
noncomputable def c359trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x166095800037ce6f4d34d67db45b611c00135800df6d8476094d60037db611c04d359f6d16d8470004d60000001c0c959358000000703598256000000383c94d359f6d16d847
noncomputable def c359trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1601402401972029187) c359trrl c359trrr
noncomputable def c359tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1739907606845068846) c359trl c359trr
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1390880145087582501) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 4 6 0xdf0037db7db45b0df6d16d16d1000003000000), (unpackWindows 23 4 6 0x4d35982535980135982564d64d34d62534d60134d66094d60004d65982562563956095934d34d32534d30134d36094d30004d359825300001360958e58e54c4d6609000000), c359t⟩
theorem c359tlll_closed : every (GhostNGram.checkLocal c359M c359S 3) c359tlll.values = true := by
  decide +kernel
theorem c359tllr_closed : every (GhostNGram.checkLocal c359M c359S 3) c359tllr.values = true := by
  decide +kernel
theorem c359tll_closed : every (GhostNGram.checkLocal c359M c359S 3) c359tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1394288786031270744) c359tlll c359tllr (by decide +kernel) c359tlll_closed c359tllr_closed
theorem c359tlrl_closed : every (GhostNGram.checkLocal c359M c359S 3) c359tlrl.values = true := by
  decide +kernel
theorem c359tlrr_closed : every (GhostNGram.checkLocal c359M c359S 3) c359tlrr.values = true := by
  decide +kernel
theorem c359tlr_closed : every (GhostNGram.checkLocal c359M c359S 3) c359tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 50433) c359tlrl c359tlrr (by decide +kernel) c359tlrl_closed c359tlrr_closed
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 3) c359tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 670304069737761132) c359tll c359tlr (by decide +kernel) c359tll_closed c359tlr_closed
theorem c359trll_closed : every (GhostNGram.checkLocal c359M c359S 3) c359trll.values = true := by
  decide +kernel
theorem c359trlr_closed : every (GhostNGram.checkLocal c359M c359S 3) c359trlr.values = true := by
  decide +kernel
theorem c359trl_closed : every (GhostNGram.checkLocal c359M c359S 3) c359trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1390825934010473817) c359trll c359trlr (by decide +kernel) c359trll_closed c359trlr_closed
theorem c359trrl_closed : every (GhostNGram.checkLocal c359M c359S 3) c359trrl.values = true := by
  decide +kernel
theorem c359trrr_closed : every (GhostNGram.checkLocal c359M c359S 3) c359trrr.values = true := by
  decide +kernel
theorem c359trr_closed : every (GhostNGram.checkLocal c359M c359S 3) c359trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1601402401972029187) c359trrl c359trrr (by decide +kernel) c359trrl_closed c359trrr_closed
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 3) c359tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1739907606845068846) c359trl c359trr (by decide +kernel) c359trl_closed c359trr_closed
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 3) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1390880145087582501) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 3276933077
noncomputable def c360tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f0ff0ffc00fcc3c03f000c0c3003c33f0
noncomputable def c360tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f100c4c31cff0ffcfff3c31
noncomputable def c360tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c360tll c360tlr
noncomputable def c360trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff7cfd0ff73fd03f70fdffc403d30f4cfd
noncomputable def c360trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc0cf00fc33cfce3038ccef33bfce
noncomputable def c360tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c360trl c360trr
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c360t⟩
theorem c360tll_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tll.values = true := by
  decide +kernel
theorem c360tlr_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tlr.values = true := by
  decide +kernel
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c360tll c360tlr (by decide +kernel) c360tll_closed c360tlr_closed
theorem c360trl_closed : every (GhostNGram.checkLocal c360M c360S 1) c360trl.values = true := by
  decide +kernel
theorem c360trr_closed : every (GhostNGram.checkLocal c360M c360S 1) c360trr.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c360trl c360trr (by decide +kernel) c360trl_closed c360trr_closed
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 4556933077
noncomputable def c361tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x24a90077aa87c2401deaa24a95eadaa892a4dab6aa1f0936adaa87c257ab6aa00005ead18000000025e51f038000180000000006024a380001800000dab460000055a9794
noncomputable def c361tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3e156a5f914f855a97e47c1e01deb0152555a97e4849556a5f91f07deadac0001e01deb00007deadac0929edab6b01f07b6adac0929f7ab6b024a78077ac0
noncomputable def c361tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2070600384) c361tlll c361tllr
noncomputable def c361tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5494000ee761250003b9d000a0001234002b6ad48d000b7ab52360f80ee97e40000000ca040f80ee97e454943ba5f921250ee97e453e03ba5f9000055a3281
noncomputable def c361tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x84943bd5af40f80ef56bd83e156d5af40000ef56bd54943bd5af612555b56bd03e156d5af400055b56bd53e0000ee760f80003b9d549556d5af54f855b56bd
noncomputable def c361tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66572008349) c361tlrl c361tlrr
noncomputable def c361tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2265685071844) c361tll c361tlr
noncomputable def c361trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x83e03bd73264acb6ad4d584943bd73240f80ef5cc953e03bd73254f855b5cc983e156d732612555b5cc983e03bd5af552555b5cc903e156d73255250ef5cc9
noncomputable def c361trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1f7ab609a4a7dead826001edab609a4a7b6ad8267c1edab609a4a9000050e7c24000143a4ac80774d592b37ab5355f0cdead4d57c3201dd3540078000826
noncomputable def c361trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2133716554965) c361trll c361trlr
noncomputable def c361trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3e00000e0d52555b59377c2401dd559525000038384940000e0e4a95ead5567c257ab555a4a936ad556929e01de099f0780778267c24dab555a4a90077556
noncomputable def c361trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x53e0000e57e0f8000395f83e03bd64dd525000395f8494000e57e1250ef593703e03bd64de0f855b593703e156d64dd4f855b593754943bd64dd4f80ef5937
noncomputable def c361trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2277764716855) c361trrl c361trrr
noncomputable def c361tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2132416321574) c361trl c361trr
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1440977213117) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1dc77ad5b5bd5adab40018000), (unpackWindows 11 3 5 0xf84a4a941f053e007c1f07c94f001f09295250000), c361t⟩
theorem c361tlll_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tlll.values = true := by
  decide +kernel
theorem c361tllr_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tllr.values = true := by
  decide +kernel
theorem c361tll_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2070600384) c361tlll c361tllr (by decide +kernel) c361tlll_closed c361tllr_closed
theorem c361tlrl_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tlrl.values = true := by
  decide +kernel
theorem c361tlrr_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tlrr.values = true := by
  decide +kernel
theorem c361tlr_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66572008349) c361tlrl c361tlrr (by decide +kernel) c361tlrl_closed c361tlrr_closed
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2265685071844) c361tll c361tlr (by decide +kernel) c361tll_closed c361tlr_closed
theorem c361trll_closed : every (GhostNGram.checkLocal c361M c361S 2) c361trll.values = true := by
  decide +kernel
theorem c361trlr_closed : every (GhostNGram.checkLocal c361M c361S 2) c361trlr.values = true := by
  decide +kernel
theorem c361trl_closed : every (GhostNGram.checkLocal c361M c361S 2) c361trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2133716554965) c361trll c361trlr (by decide +kernel) c361trll_closed c361trlr_closed
theorem c361trrl_closed : every (GhostNGram.checkLocal c361M c361S 2) c361trrl.values = true := by
  decide +kernel
theorem c361trrr_closed : every (GhostNGram.checkLocal c361M c361S 2) c361trrr.values = true := by
  decide +kernel
theorem c361trr_closed : every (GhostNGram.checkLocal c361M c361S 2) c361trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2277764716855) c361trrl c361trrr (by decide +kernel) c361trrl_closed c361trrr_closed
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2132416321574) c361trl c361trr (by decide +kernel) c361trl_closed c361trr_closed
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 2) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1440977213117) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 5836933077
noncomputable def c362tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff00fcc3f03fccfc0ff000c0c300fc3ff0
noncomputable def c362tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd3fc7ff130f43f1fff00f1c3c73f1
noncomputable def c362tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c362tll c362tlr
noncomputable def c362trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccefff4c0e333b3fd33f7cfd0ff4ffd
noncomputable def c362trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3c00fff38033c0cf00f
noncomputable def c362tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c362trl c362trr
noncomputable def c362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c362tl c362tr
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c362t⟩
theorem c362tll_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tll.values = true := by
  decide +kernel
theorem c362tlr_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tlr.values = true := by
  decide +kernel
theorem c362tl_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c362tll c362tlr (by decide +kernel) c362tll_closed c362tlr_closed
theorem c362trl_closed : every (GhostNGram.checkLocal c362M c362S 1) c362trl.values = true := by
  decide +kernel
theorem c362trr_closed : every (GhostNGram.checkLocal c362M c362S 1) c362trr.values = true := by
  decide +kernel
theorem c362tr_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c362trl c362trr (by decide +kernel) c362trl_closed c362trr_closed
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c362tl c362tr (by decide +kernel) c362tl_closed c362tr_closed
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 8396933077
noncomputable def c363tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc4303d003f00ffc003c403f00cfc03330000c330300fcc00ff0
noncomputable def c363tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3ccfcf300ccc0cf3333c300e0cf380ffd033f433fd0fff43fce
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c363t⟩
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tl.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tr.values = true := by
  decide +kernel
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 2) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 9676933077
noncomputable def c364tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfc0ff00fcc3f0cfccfc0ff000c0c300fc3ff0
noncomputable def c364tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc40f1c3c7cf1f0c4f313ff3ffc30c7f31
noncomputable def c364tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c364tll c364tlr
noncomputable def c364trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff4cfdf3f43fdf0f40fd3fc7ff130f70fd
noncomputable def c364trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f033c03f0cff338fce303bc0e333bfce
noncomputable def c364tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c364trl c364trr
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c364t⟩
theorem c364tll_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tll.values = true := by
  decide +kernel
theorem c364tlr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tlr.values = true := by
  decide +kernel
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c364tll c364tlr (by decide +kernel) c364tll_closed c364tlr_closed
theorem c364trl_closed : every (GhostNGram.checkLocal c364M c364S 1) c364trl.values = true := by
  decide +kernel
theorem c364trr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364trr.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c364trl c364trr (by decide +kernel) c364trl_closed c364trr_closed
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 12236933077
noncomputable def c365tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f0ff0ffc00fcf3c03f000c0c30f0c33f0
noncomputable def c365tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f73f13fc7ff103c70f1cff0ffcfff03f1
noncomputable def c365tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c365tll c365tlr
noncomputable def c365trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33bffd3038cce0ff73fdc3f4cfdf3f4ffd
noncomputable def c365trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cffccf00fc33fc33ff3b03330ccf33
noncomputable def c365tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c365trl c365trr
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c365t⟩
theorem c365tll_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tll.values = true := by
  decide +kernel
theorem c365tlr_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tlr.values = true := by
  decide +kernel
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c365tll c365tlr (by decide +kernel) c365tll_closed c365tlr_closed
theorem c365trl_closed : every (GhostNGram.checkLocal c365M c365S 1) c365trl.values = true := by
  decide +kernel
theorem c365trr_closed : every (GhostNGram.checkLocal c365M c365S 1) c365trr.values = true := by
  decide +kernel
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c365trl c365trr (by decide +kernel) c365trl_closed c365trr_closed
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 14796933077
noncomputable def c366tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x167d675b45f3c00000000b4c5000006d12d31458f5400dd6cc0958f000003000000000000c015307000003004d61c00000c00000075b44300
noncomputable def c366tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1400002c3400000000c50100001b4431405f58f0000d5745992400e16d6004d685b45f644d66400dd25b1f58f0000d584
noncomputable def c366tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 81608006488) c366tll c366tlr
noncomputable def c366trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1375b4562e7d63c375b455563d500000c0e0004c000058b992560000e13d3d5300003747404d60000dd1d4d664385b449400000dd6d14d
noncomputable def c366trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x59f5800e13dbc04d60dd6d94759f5800dd3dbc04d6000007034d67c385b591966490000d6763d53000001c0d925600000f0f
noncomputable def c366tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 551538457499206) c366trl c366trr
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 23449586445) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0xe100374385b0dd6dd6d10000c0000), (unpackWindows 12 3 6 0x7d67d359f4d66567d601359925658f5400137d63cf54c599240000), c366t⟩
theorem c366tll_closed : every (GhostNGram.checkLocal c366M c366S 2) c366tll.values = true := by
  decide +kernel
theorem c366tlr_closed : every (GhostNGram.checkLocal c366M c366S 2) c366tlr.values = true := by
  decide +kernel
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 2) c366tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 81608006488) c366tll c366tlr (by decide +kernel) c366tll_closed c366tlr_closed
theorem c366trl_closed : every (GhostNGram.checkLocal c366M c366S 2) c366trl.values = true := by
  decide +kernel
theorem c366trr_closed : every (GhostNGram.checkLocal c366M c366S 2) c366trr.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 2) c366tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 551538457499206) c366trl c366trr (by decide +kernel) c366trl_closed c366trr_closed
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 2) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 23449586445) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 16076933077
noncomputable def c367tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcffc00fcc3f33f000c0c300fc0ff0
noncomputable def c367tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc7c313ff3ffc30c40f1
noncomputable def c367tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c367tll c367tlr
noncomputable def c367trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff4cfd30f40fdc3f7cfd
noncomputable def c367trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fffce333bcce3f3b033
noncomputable def c367tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c367trl c367trr
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c367t⟩
theorem c367tll_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tll.values = true := by
  decide +kernel
theorem c367tlr_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tlr.values = true := by
  decide +kernel
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c367tll c367tlr (by decide +kernel) c367tll_closed c367tlr_closed
theorem c367trl_closed : every (GhostNGram.checkLocal c367M c367S 1) c367trl.values = true := by
  decide +kernel
theorem c367trr_closed : every (GhostNGram.checkLocal c367M c367S 1) c367trr.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c367trl c367trr (by decide +kernel) c367trl_closed c367trr_closed
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 17356933077
noncomputable def c368tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x26a9e6b9aa87c279ae6aa26a9deb9aa89aa601deaa1f098077aa87c277ae6aa000066ad18000000025e51f038000180000000006026a3800018000017ab460000055a9794
noncomputable def c368tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3bd5af400057356bd54d4000ee761350003b9d03e0000ee74002800048d000b7ab52340000003281001f7ae6b00007e6b9ac00001568ca04002e6ad48d
noncomputable def c368tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2013756096) c368tll c368tlr
noncomputable def c368trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7c2601dd55a6a9deb9556001f7ab6098007e6ad8269aa601dd5580f85735ccd9aa600014395355735ccd84d43bd73340f80ef5ccd84d55cd73340078000826
noncomputable def c368trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x54d55cd679e13557359e784d4000e77d5350ef59e784d43bd679c0f80ef59b703e15cd66dd53500003839aa79ae5559f09e6b955603e00000e0d53500039df
noncomputable def c368tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2132953240918) c368trl c368trr
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1457351777485) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x66b9bd7201deb9a8ef5cd5b7ab40018000), (unpackWindows 7 3 5 0xf84e6a981f0001f09a95350000), c368t⟩
theorem c368tll_closed : every (GhostNGram.checkLocal c368M c368S 2) c368tll.values = true := by
  decide +kernel
theorem c368tlr_closed : every (GhostNGram.checkLocal c368M c368S 2) c368tlr.values = true := by
  decide +kernel
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 2) c368tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2013756096) c368tll c368tlr (by decide +kernel) c368tll_closed c368tlr_closed
theorem c368trl_closed : every (GhostNGram.checkLocal c368M c368S 2) c368trl.values = true := by
  decide +kernel
theorem c368trr_closed : every (GhostNGram.checkLocal c368M c368S 2) c368trr.values = true := by
  decide +kernel
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 2) c368tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2132953240918) c368trl c368trr (by decide +kernel) c368trl_closed c368trr_closed
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 2) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1457351777485) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 18636933077
noncomputable def c369tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fccff3ff003f30fc0fc33f000c0c30f0c0ff0
noncomputable def c369tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f7ff130f40fd0fc73f1fff00f1c3c4ff1
noncomputable def c369tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c369tll c369tlr
noncomputable def c369trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcec0ccccef338fce3ff7ffdf3f43fdcff4c0e
noncomputable def c369trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcffcffcffff0ff0fff0cf03f30fccff
noncomputable def c369tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c369trl c369trr
noncomputable def c369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c369tl c369tr
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c369t⟩
theorem c369tll_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tll.values = true := by
  decide +kernel
theorem c369tlr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tlr.values = true := by
  decide +kernel
theorem c369tl_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c369tll c369tlr (by decide +kernel) c369tll_closed c369tlr_closed
theorem c369trl_closed : every (GhostNGram.checkLocal c369M c369S 1) c369trl.values = true := by
  decide +kernel
theorem c369trr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369trr.values = true := by
  decide +kernel
theorem c369tr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c369trl c369trr (by decide +kernel) c369trl_closed c369trr_closed
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c369tl c369tr (by decide +kernel) c369tl_closed c369tr_closed
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 21196933077
noncomputable def c370tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfccfc0ff0ffc3cf000c0c3033c03f0
noncomputable def c370tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc7ffc0ff33fc3ff00f1
noncomputable def c370tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c370tll c370tlr
noncomputable def c370trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff4cfd30f40fdc3f7cfd
noncomputable def c370trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fffce333bcce3f3b033
noncomputable def c370tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c370trl c370trr
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c370t⟩
theorem c370tll_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tll.values = true := by
  decide +kernel
theorem c370tlr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tlr.values = true := by
  decide +kernel
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c370tll c370tlr (by decide +kernel) c370tll_closed c370tlr_closed
theorem c370trl_closed : every (GhostNGram.checkLocal c370M c370S 1) c370trl.values = true := by
  decide +kernel
theorem c370trr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370trr.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c370trl c370trr (by decide +kernel) c370trl_closed c370trr_closed
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 1) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 22476933077
noncomputable def c371tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f00fcc3f0cfccfc0ff000c0c300fc3ff0
noncomputable def c371tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc7cf10fc73f103c70f1cff0ffcfff0cf1
noncomputable def c371tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c371tll c371tlr
noncomputable def c371trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff43fdcff4ffdc3f4cfd30f7c3d03f7cfd
noncomputable def c371trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0cf03fc3fcfcef038ccef33bfce
noncomputable def c371tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c371trl c371trr
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c371t⟩
theorem c371tll_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tll.values = true := by
  decide +kernel
theorem c371tlr_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tlr.values = true := by
  decide +kernel
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c371tll c371tlr (by decide +kernel) c371tll_closed c371tlr_closed
theorem c371trl_closed : every (GhostNGram.checkLocal c371M c371S 1) c371trl.values = true := by
  decide +kernel
theorem c371trr_closed : every (GhostNGram.checkLocal c371M c371S 1) c371trr.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c371trl c371trr (by decide +kernel) c371trl_closed c371trr_closed
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 2316933077
noncomputable def c372tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa7ab563400055a3281000a00016361248007ae003df56adf71ef7d5ab7dc0000000ca05f0900074d403e07ab7721ef81eaddc8000156ade50000000018000007ab4600000000b794001e001eb00007d5ab7dc
noncomputable def c372tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1ef800f593792700000e0c0f800f59377bde7ab60b80079ead82e03de7ab60b80f80000383849200030780fb9ead5ed7bee7ab57b40f7d5bbbc1000003d5af4007d5bbbc17bdf56eef04007800082e
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2132720703141) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ea7ab40038000), (unpackWindows 8 3 5 0x7c24f7c00f83def03de003e1248000), c372t⟩
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tl.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tr.values = true := by
  decide +kernel
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 2) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2132720703141) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 1165893077
noncomputable def c373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cccc230380f100c033c03f0c3d
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c373t⟩
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  decide +kernel
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 2508933077
noncomputable def c374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f03333ccc3d00c00fc03c4c0e
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c374t⟩
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  decide +kernel
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 8908933077
noncomputable def c375t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfcfccff3c3cf033cccccf33038c3d3cf40fc00c033003c4f0e
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c375t⟩
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  decide +kernel
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 15308933077
noncomputable def c376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3cf03333cc3ff30380f130f4cfc00c00fcf3f3c0e
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c376t⟩
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  decide +kernel
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 469573077
noncomputable def c377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3230380f100c003c03f0c3d
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c377t⟩
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  decide +kernel
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 533573077
noncomputable def c378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3230380f100c003c03f0c3d
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c378t⟩
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  decide +kernel
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 730373077
noncomputable def c379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f4f3d0ff00f10fc43f03fc0f3000c0c3033c00fc
noncomputable def c379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc3333c38cce3f3800e3038ffd33f43fd000830e
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c379t⟩
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tl.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tr.values = true := by
  decide +kernel
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 731973077
noncomputable def c380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf43fc03c4c3df3c3ff000c3c30fcc00fc
noncomputable def c380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccccce3f38c33303830e3ff40320038f0e
noncomputable def c380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c380tl c380tr
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c380t⟩
theorem c380tl_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tl.values = true := by
  decide +kernel
theorem c380tr_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tr.values = true := by
  decide +kernel
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c380tl c380tr (by decide +kernel) c380tl_closed c380tr_closed
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 476773077
noncomputable def c381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0e030c00ef0f403230380f133c4cfc00c00fc0cc4c3d
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c381t⟩
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  decide +kernel
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 5852933077
noncomputable def c382tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a75bd6ea26a9d6f5ba802a601d6ea26a98075ba800015bd6ea00000ea769400017a9da526a98000180000000006000a980001800000001da500000075ba8
noncomputable def c382tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x54d4000eb340050eb7acd00017adca04002800038d0014000eb366a9deb77d40000000ca066a98eb77d49aa6000df500a98eb77d402a77addf500000eb7281
noncomputable def c382tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 45499824084) c382tll c382tlr
noncomputable def c382trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x54d4000268d53500759a3001b5bd6079537807545e54df5bd5179537800040e001a000207800280753dd00157adeb355355eb7acd000b5bd4f74006807581e
noncomputable def c382trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1401d670c00556f59c302a77aa14fe6a9dea853f0014000270e6a9800853f02a63aa14fc0005eb0537000000414dc0000eb053702a600214fe6a98ea853f
noncomputable def c382tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1457427274147) c382trl c382trr
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1457351523021) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2f5b8eb7adea01d40018000), (unpackWindows 5 3 5 0x4d5302a6a9a80050000), c382t⟩
theorem c382tll_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tll.values = true := by
  decide +kernel
theorem c382tlr_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tlr.values = true := by
  decide +kernel
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 45499824084) c382tll c382tlr (by decide +kernel) c382tll_closed c382tlr_closed
theorem c382trl_closed : every (GhostNGram.checkLocal c382M c382S 2) c382trl.values = true := by
  decide +kernel
theorem c382trr_closed : every (GhostNGram.checkLocal c382M c382S 2) c382trr.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1457427274147) c382trl c382trr (by decide +kernel) c382trl_closed c382trr_closed
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 2) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1457351523021) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 99973077
noncomputable def c383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc0ff33fc3ff00fc00c3c30f0f30fc
noncomputable def c383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300330f8cfef3fbcfdc3c4c3d33f7c02
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c383t⟩
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tl.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tr.values = true := by
  decide +kernel
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 163973077
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3130c73fc3ff3ffc03f30fc00c3c30f0f03fc
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00cc3e33fbcfe33f7cfd03c70f130f7c02
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 227973077
noncomputable def c385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c73fc3ff3ffc03f30fc00c3c30f0f03fc
noncomputable def c385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00ccfef3f8003000bc0230f4cfdf3f4c3e
noncomputable def c385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c385tl c385tr
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c385t⟩
theorem c385tl_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tl.values = true := by
  decide +kernel
theorem c385tr_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tr.values = true := by
  decide +kernel
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c385tl c385tr (by decide +kernel) c385tl_closed c385tr_closed
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 291973077
noncomputable def c386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c73fc3ff3ffc03f30fc00c3c30f0f03fc
noncomputable def c386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300333fbcfe000fc0230f4cfdf3f4c3e
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c386t⟩
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tl.values = true := by
  decide +kernel
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tr.values = true := by
  decide +kernel
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 419973077
noncomputable def c387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f10ff0ffcfff3c3c03f3c3000c0c300fc3cfc
noncomputable def c387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffb00333fbcfe3ffbc0230fbcfd03f4cfd3ff7c3e
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c387t⟩
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tl.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tr.values = true := by
  decide +kernel
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 483973077
noncomputable def c388tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c313ff3ffc30c40fc00c3c30f0f03fc
noncomputable def c388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00ccfef3fbc0230f4cfdf3f4c3e
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c388t⟩
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tl.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tr.values = true := by
  decide +kernel
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 547973077
noncomputable def c389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ffcfff00fc00c3c30f0f03fc
noncomputable def c389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00ccfef3fbc0233f7cfd3008c3e
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c389t⟩
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tl.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tr.values = true := by
  decide +kernel
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 739973077
noncomputable def c390tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3fc3ff0f0f03f000c0c30f0c33f0
noncomputable def c390tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4ffcf3f03fccff3ffc
noncomputable def c390tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c390tll c390tlr
noncomputable def c390trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdf3f43fdcff70fdffc4c3d03f4cfd
noncomputable def c390trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccffefff8cfef008c3ef0fbcfe
noncomputable def c390tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c390trl c390trr
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c390t⟩
theorem c390tll_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tll.values = true := by
  decide +kernel
theorem c390tlr_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tlr.values = true := by
  decide +kernel
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c390tll c390tlr (by decide +kernel) c390tll_closed c390tlr_closed
theorem c390trl_closed : every (GhostNGram.checkLocal c390M c390S 1) c390trl.values = true := by
  decide +kernel
theorem c390trr_closed : every (GhostNGram.checkLocal c390M c390S 1) c390trr.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c390trl c390trr (by decide +kernel) c390trl_closed c390trr_closed
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 803973077
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c73fc3ff3ffc03f30fc00c3c30f0f03fc
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccc3e33fbcfe33f7cfd03c70f130f7c02
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 867973077
noncomputable def c392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c73fc3ff3ffc03f30fc00c3c30f0f03fc
noncomputable def c392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303330f8cfef3f8c0230f4cfdf3f7c02
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c392t⟩
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tl.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tr.values = true := by
  decide +kernel
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 931973077
noncomputable def c393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c73fc3ff3ffc03f30fc00c3c30f0f03fc
noncomputable def c393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfcfec0ccc33f008c3e30f4cfdf3f4cfe
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c393t⟩
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tl.values = true := by
  decide +kernel
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tr.values = true := by
  decide +kernel
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 1059973077
noncomputable def c394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10fc4ffcf3f03fcfff03f0f0f0cf000c3c30f3c00fc
noncomputable def c394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffec0cfcfef0f8cfe3ffbffdf0083fd33f7cfd3ff4c3e
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c394t⟩
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tl.values = true := by
  decide +kernel
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tr.values = true := by
  decide +kernel
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 1123973077
noncomputable def c395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133c43fc3ff3ffc03f0cfc00c3c30f0f3cfc
noncomputable def c395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfc3e33fbcfef3f7c0230f7c3d33f4c3e
noncomputable def c395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c395tl c395tr
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c395t⟩
theorem c395tl_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tl.values = true := by
  decide +kernel
theorem c395tr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tr.values = true := by
  decide +kernel
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c395tl c395tr (by decide +kernel) c395tl_closed c395tr_closed
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 10276773077
noncomputable def c396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f130f7ffc0ff0ffc03c7c3c03f3c3000c0c300fc3cfc
noncomputable def c396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03cffe33fbcfefff803e30f8ffd33f7cfdf00bc3e
noncomputable def c396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c396tl c396tr
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c396t⟩
theorem c396tl_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tl.values = true := by
  decide +kernel
theorem c396tr_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tr.values = true := by
  decide +kernel
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c396tl c396tr (by decide +kernel) c396tl_closed c396tr_closed
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 23076773077
noncomputable def c397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff3c3c00c3c3030f00fc
noncomputable def c397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33fbcfe30fcc3e33f7cfdf0080fe
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c397t⟩
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tl.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tr.values = true := by
  decide +kernel
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 101573077
noncomputable def c398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffcf0f00fc00c3030f0c0cfc
noncomputable def c398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef00cc3ef0f8cfe33f7cfdf3c4c3df0f7c32
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c398t⟩
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tl.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tr.values = true := by
  decide +kernel
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 165573077
noncomputable def c399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303130c73fc3ff3ffc03f30fc00c3c30f0f03fc
noncomputable def c399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cc3e33fbcfe33f7cfd03c70f130f7c32
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c399t⟩
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tl.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tr.values = true := by
  decide +kernel
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 229573077
noncomputable def c400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c73fc3ff3ffc03f30fc00c3c30f0f03fc
noncomputable def c400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00ccfef3f8c03c0cbc3230f4cfdf3f4c3e
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c400t⟩
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tl.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tr.values = true := by
  decide +kernel
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 293573077
noncomputable def c401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c73fc3ff3ffc03f30fc00c3c30f0f03fc
noncomputable def c401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00fcfe000f003f0c8c3e30f4cfdf3f4cfe
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c401t⟩
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tl.values = true := by
  decide +kernel
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tr.values = true := by
  decide +kernel
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 421573077
noncomputable def c402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff3c3c00c3c3030f00fc
noncomputable def c402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00ccfef3fbc3230f4cfdf3f4c3e
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c402t⟩
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tl.values = true := by
  decide +kernel
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tr.values = true := by
  decide +kernel
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 485573077
noncomputable def c403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fc3ff3ffc03f0cfc00c3c30f0f3cfc
noncomputable def c403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03f0f8cfef3fbc32f0f4cfdf3f4c3e
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c403t⟩
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tl.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tr.values = true := by
  decide +kernel
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 549573077
noncomputable def c404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ffcfff00fc00c3c30f0f03fc
noncomputable def c404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00ccfef3f8c3e33f7cfdf0cbc3e
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c404t⟩
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tl.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tr.values = true := by
  decide +kernel
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 741573077
noncomputable def c405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cccfef3fbc3233f7cfd30f80f13ff3ffc03f0030f0c3c3c0ff0c3d
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c405t⟩
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  decide +kernel
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 805573077
noncomputable def c406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4ffcfff00fc00c3c30f0f03fc
noncomputable def c406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3fbc3230f4cfdf3f4c3e
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c406t⟩
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tl.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tr.values = true := by
  decide +kernel
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 869573077
noncomputable def c407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cccfef3fbc3233f7cfd30f80f13ff3ffc03f0030f0c3c3c0ff0c3d
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c407t⟩
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  decide +kernel
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part164
