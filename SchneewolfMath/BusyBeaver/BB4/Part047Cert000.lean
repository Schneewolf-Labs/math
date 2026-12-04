import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part047
noncomputable def c0M : Machine 4 := unpackMachine4 300467
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303dc00bcf1c3c4cf100f4031c0c4c0c0000c00f0300f1
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 460467
noncomputable def c1t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303dc00bcf1c3c4cf100f4031c0c4c0c0000c00f0300f1
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1t⟩
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  decide +kernel
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 64780467
noncomputable def c2t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00800300f4cf1f3c703d03c4031c0c4c0c0000c00f0330f1
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2t⟩
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  decide +kernel
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 128780467
noncomputable def c3t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00800300f4cf1f3c703d03c4031c0c4c0c0000c00f0330f1
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c3t⟩
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  decide +kernel
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 387980467
noncomputable def c4tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccc0f33c0c0330cccf00000c00030003000c0c
noncomputable def c4tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf130c7c31ff30031c0c40f1
noncomputable def c4tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c4tll c4tlr
noncomputable def c4trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff70fd33f7cfd30f7c3dffc403dc0f40fd
noncomputable def c4trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ce0f3b3ce003b00efff4002c0080ce
noncomputable def c4tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4trl c4trr
noncomputable def c4t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c4tl c4tr
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4t⟩
theorem c4tll_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tll.values = true := by
  decide +kernel
theorem c4tlr_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tlr.values = true := by
  decide +kernel
theorem c4tl_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c4tll c4tlr (by decide +kernel) c4tll_closed c4tlr_closed
theorem c4trl_closed : every (GhostNGram.checkLocal c4M c4S 1) c4trl.values = true := by
  decide +kernel
theorem c4trr_closed : every (GhostNGram.checkLocal c4M c4S 1) c4trr.values = true := by
  decide +kernel
theorem c4tr_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4trl c4trr (by decide +kernel) c4trl_closed c4trr_closed
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c4tl c4tr (by decide +kernel) c4tl_closed c4tr_closed
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 391180467
noncomputable def c5tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfccf030cccf333c0000030003000c0c
noncomputable def c5tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c3c4cf1f3c7c3100c703130c40f1
noncomputable def c5tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c5tll c5tlr
noncomputable def c5trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0f40fdc3f703d3fc7ff100f4c3d
noncomputable def c5trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03b0cecf3bffd0ff73fd3ff7002
noncomputable def c5tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c5trl c5trr
noncomputable def c5t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c5tl c5tr
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c5t⟩
theorem c5tll_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tll.values = true := by
  decide +kernel
theorem c5tlr_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tlr.values = true := by
  decide +kernel
theorem c5tl_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c5tll c5tlr (by decide +kernel) c5tll_closed c5tlr_closed
theorem c5trl_closed : every (GhostNGram.checkLocal c5M c5S 1) c5trl.values = true := by
  decide +kernel
theorem c5trr_closed : every (GhostNGram.checkLocal c5M c5S 1) c5trr.values = true := by
  decide +kernel
theorem c5tr_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c5trl c5trr (by decide +kernel) c5trl_closed c5trr_closed
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c5tl c5tr (by decide +kernel) c5tl_closed c5tr_closed
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 394380467
noncomputable def c6tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff30cccf330fccf000c0c00030003003c0c
noncomputable def c6tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc7cf10fc73f103c70f1c0c4c31f0c4cf1
noncomputable def c6tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c6tll c6tlr
noncomputable def c6trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff4cfdf3f43fdf0f40fd00f703d30f70fd
noncomputable def c6trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ce0f3b3ce003b00efff4002c0080ce
noncomputable def c6tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c6trl c6trr
noncomputable def c6t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c6tl c6tr
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c6t⟩
theorem c6tll_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tll.values = true := by
  decide +kernel
theorem c6tlr_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tlr.values = true := by
  decide +kernel
theorem c6tl_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c6tll c6tlr (by decide +kernel) c6tll_closed c6tlr_closed
theorem c6trl_closed : every (GhostNGram.checkLocal c6M c6S 1) c6trl.values = true := by
  decide +kernel
theorem c6trr_closed : every (GhostNGram.checkLocal c6M c6S 1) c6trr.values = true := by
  decide +kernel
theorem c6tr_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c6trl c6trr (by decide +kernel) c6trl_closed c6trr_closed
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c6tl c6tr (by decide +kernel) c6tl_closed c6tr_closed
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 397580467
noncomputable def c7t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc000cc00230038303d00fc4003d003f430310c33000313c00000003000030000c03000f1
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c7t⟩
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 2) c7t.values = true := by
  decide +kernel
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 403980467
noncomputable def c8t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc000cc00230038303d00fc4003d003f430310c33000313c00000003000030000c03000f1
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c8t⟩
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 2) c8t.values = true := by
  decide +kernel
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 407180467
noncomputable def c9t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc000cc00230038303d00fc4003d003f430310c33000313c00000003000030000c03000f1
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c9t⟩
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 2) c9t.values = true := by
  decide +kernel
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 410380467
noncomputable def c10tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10c33000310c0c4f00000000c0000c000300c
noncomputable def c10tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3000cc00ec000cc002000f4303d003f43002
noncomputable def c10t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c10tl c10tr
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c10t⟩
theorem c10tl_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tl.values = true := by
  decide +kernel
theorem c10tr_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tr.values = true := by
  decide +kernel
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 2) c10t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c10tl c10tr (by decide +kernel) c10tl_closed c10tr_closed
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 413580467
noncomputable def c11tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c430cc000c430313c000000c00000c0000c000300c
noncomputable def c11tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003300380003c000c0002000f4303d003f4c002
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c11t⟩
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tl.values = true := by
  decide +kernel
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tr.values = true := by
  decide +kernel
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 2) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 419980467
noncomputable def c12tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfccf030cccf333c0000030003000c0c
noncomputable def c12tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c3c4cf1f3c7c3100c703130c40f1
noncomputable def c12tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c12tll c12tlr
noncomputable def c12trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0f40fdc3f703d3fc7ff100f4c3d
noncomputable def c12trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fb0fecffbffd0ff73fd3ff7002
noncomputable def c12tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c12trl c12trr
noncomputable def c12t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c12tl c12tr
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c12t⟩
theorem c12tll_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tll.values = true := by
  decide +kernel
theorem c12tlr_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tlr.values = true := by
  decide +kernel
theorem c12tl_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c12tll c12tlr (by decide +kernel) c12tll_closed c12tlr_closed
theorem c12trl_closed : every (GhostNGram.checkLocal c12M c12S 1) c12trl.values = true := by
  decide +kernel
theorem c12trr_closed : every (GhostNGram.checkLocal c12M c12S 1) c12trr.values = true := by
  decide +kernel
theorem c12tr_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c12trl c12trr (by decide +kernel) c12trl_closed c12trr_closed
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c12tl c12tr (by decide +kernel) c12tl_closed c12tr_closed
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 423180467
noncomputable def c13tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfccf030cccf333c0000030003000c0c
noncomputable def c13tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c3c4cf1f3c7c3100c703130c40f1
noncomputable def c13tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c13tll c13tlr
noncomputable def c13trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0f40fdc3f703d3fc7ff100f4c3d
noncomputable def c13trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fb0fecffbffd0ff73fd3ff7002
noncomputable def c13tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c13trl c13trr
noncomputable def c13t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c13tl c13tr
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c13t⟩
theorem c13tll_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tll.values = true := by
  decide +kernel
theorem c13tlr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tlr.values = true := by
  decide +kernel
theorem c13tl_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c13tll c13tlr (by decide +kernel) c13tll_closed c13tlr_closed
theorem c13trl_closed : every (GhostNGram.checkLocal c13M c13S 1) c13trl.values = true := by
  decide +kernel
theorem c13trr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13trr.values = true := by
  decide +kernel
theorem c13tr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c13trl c13trr (by decide +kernel) c13trl_closed c13trr_closed
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c13tl c13tr (by decide +kernel) c13tl_closed c13tr_closed
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 426380467
noncomputable def c14tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc7031f330fccff30c0cf030c000003000f000ccc
noncomputable def c14tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f73f13fc7ff133c7cf1f0c40f1c3c43f1
noncomputable def c14tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c14tll c14tlr
noncomputable def c14trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3002300b3fd3ff7ffd33f7cfdf0f40fdc3f43fd
noncomputable def c14trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c00f3fe3ffbffec3f8cfec0f8c3ef0fbcfe
noncomputable def c14tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c14trl c14trr
noncomputable def c14t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c14tl c14tr
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c14t⟩
theorem c14tll_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tll.values = true := by
  decide +kernel
theorem c14tlr_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tlr.values = true := by
  decide +kernel
theorem c14tl_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c14tll c14tlr (by decide +kernel) c14tll_closed c14tlr_closed
theorem c14trl_closed : every (GhostNGram.checkLocal c14M c14S 1) c14trl.values = true := by
  decide +kernel
theorem c14trr_closed : every (GhostNGram.checkLocal c14M c14S 1) c14trr.values = true := by
  decide +kernel
theorem c14tr_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c14trl c14trr (by decide +kernel) c14trl_closed c14trr_closed
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c14tl c14tr (by decide +kernel) c14tl_closed c14tr_closed
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 439180467
noncomputable def c15tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfccf030cccf333c0000030003000c0c
noncomputable def c15tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c3c4cf1f3c7c3100c703130c40f1
noncomputable def c15tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c15tll c15tlr
noncomputable def c15trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0f40fdc3f703d3fc7ff100f4c3d
noncomputable def c15trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fb0fecffbffd0ff73fd3ff7002
noncomputable def c15tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c15trl c15trr
noncomputable def c15t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c15tl c15tr
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c15t⟩
theorem c15tll_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tll.values = true := by
  decide +kernel
theorem c15tlr_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tlr.values = true := by
  decide +kernel
theorem c15tl_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c15tll c15tlr (by decide +kernel) c15tll_closed c15tlr_closed
theorem c15trl_closed : every (GhostNGram.checkLocal c15M c15S 1) c15trl.values = true := by
  decide +kernel
theorem c15trr_closed : every (GhostNGram.checkLocal c15M c15S 1) c15trr.values = true := by
  decide +kernel
theorem c15tr_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c15trl c15trr (by decide +kernel) c15trl_closed c15trr_closed
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c15tl c15tr (by decide +kernel) c15tl_closed c15tr_closed
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 448780467
noncomputable def c16t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00800300f4cf1f3c703d03c4031c0c4c0c0000c00f0330f1
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c16t⟩
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  decide +kernel
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 1856780467
noncomputable def c17t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30030003cc002c000cc003000c400f10000030000c030003d
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c17t⟩
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 2) c17t.values = true := by
  decide +kernel
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 3136780467
noncomputable def c18tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf1f0300310000c003033031
noncomputable def c18tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c00fc03cc0fc00cc03c0f7002000fc03
noncomputable def c18t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c18tl c18tr
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c18t⟩
theorem c18tl_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tl.values = true := by
  decide +kernel
theorem c18tr_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tr.values = true := by
  decide +kernel
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c18tl c18tr (by decide +kernel) c18tl_closed c18tr_closed
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 8256780467
noncomputable def c19t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30030003cc002c000cc003000c400f10000030000c030003d
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c19t⟩
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 2) c19t.values = true := by
  decide +kernel
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 9536780467
noncomputable def c20t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30030003cc002c000cc003000c400f10000030000c030003d
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c20t⟩
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 2) c20t.values = true := by
  decide +kernel
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 10816780467
noncomputable def c21t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30030003f00033000800033000c00f1000f4300c000003000000c40002
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c21t⟩
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 2) c21t.values = true := by
  decide +kernel
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 14656780467
noncomputable def c22t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3003000fcc002c000cc003000c400f10000030000c030003d
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c22t⟩
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 2) c22t.values = true := by
  decide +kernel
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 22336780467
noncomputable def c23t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3003000fcc002c000cc003000c400f10000030000c030003d
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c23t⟩
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 2) c23t.values = true := by
  decide +kernel
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 23616780467
noncomputable def c24t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00c003f0030b00033000c00f1000f4300c000003000000c4c002
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c24t⟩
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 2) c24t.values = true := by
  decide +kernel
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 704780467
noncomputable def c25t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00803300f4cf1f3c703d03c4031c0c4c0c0000c00f0330f1
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c25t⟩
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  decide +kernel
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 771980467
noncomputable def c26tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3f300cc3333ccc0030c0c0000c00f003c0c
noncomputable def c26tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc7cf10fc73f103c70f100c703130c4cf1
noncomputable def c26tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c26tll c26tlr
noncomputable def c26trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff4cfdf3f43fdf0f40fd00f703d30f70fd
noncomputable def c26trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0ce0f3b3ce003b00efff4002c0080ce
noncomputable def c26tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c26trl c26trr
noncomputable def c26t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c26tl c26tr
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c26t⟩
theorem c26tll_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tll.values = true := by
  decide +kernel
theorem c26tlr_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tlr.values = true := by
  decide +kernel
theorem c26tl_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c26tll c26tlr (by decide +kernel) c26tll_closed c26tlr_closed
theorem c26trl_closed : every (GhostNGram.checkLocal c26M c26S 1) c26trl.values = true := by
  decide +kernel
theorem c26trr_closed : every (GhostNGram.checkLocal c26M c26S 1) c26trr.values = true := by
  decide +kernel
theorem c26tr_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c26trl c26trr (by decide +kernel) c26trl_closed c26trr_closed
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c26tl c26tr (by decide +kernel) c26tl_closed c26tr_closed
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 775180467
noncomputable def c27tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc3333ccc3f30c0c0000c00f003c0c
noncomputable def c27tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc7cf10fc70f1c0c4c3103c4cf1
noncomputable def c27tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c27tll c27tlr
noncomputable def c27trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f4c3dffc403dc0f7c3d
noncomputable def c27trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0cecf3b002cff4ffdfff700e
noncomputable def c27tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c27trl c27trr
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c27t⟩
theorem c27tll_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tll.values = true := by
  decide +kernel
theorem c27tlr_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tlr.values = true := by
  decide +kernel
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c27tll c27tlr (by decide +kernel) c27tll_closed c27tlr_closed
theorem c27trl_closed : every (GhostNGram.checkLocal c27M c27S 1) c27trl.values = true := by
  decide +kernel
theorem c27trr_closed : every (GhostNGram.checkLocal c27M c27S 1) c27trr.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c27trl c27trr (by decide +kernel) c27trl_closed c27trr_closed
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 778380467
noncomputable def c28tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7ccc3f33fcc3033c0c0000c00f000ccc
noncomputable def c28tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc4cf130c40f1c3c7cf1
noncomputable def c28tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c28tll c28tlr
noncomputable def c28trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff7cfd0ff73fd03f70fdc0f4c3df0f4cfd
noncomputable def c28trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3383cecf3b00e000b00200380ce
noncomputable def c28tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c28trl c28trr
noncomputable def c28t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c28tl c28tr
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c28t⟩
theorem c28tll_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tll.values = true := by
  decide +kernel
theorem c28tlr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tlr.values = true := by
  decide +kernel
theorem c28tl_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c28tll c28tlr (by decide +kernel) c28tll_closed c28tlr_closed
theorem c28trl_closed : every (GhostNGram.checkLocal c28M c28S 1) c28trl.values = true := by
  decide +kernel
theorem c28trr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28trr.values = true := by
  decide +kernel
theorem c28tr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c28trl c28trr (by decide +kernel) c28trl_closed c28trr_closed
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c28tl c28tr (by decide +kernel) c28tl_closed c28tr_closed
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 781580467
noncomputable def c29tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cc0c33330cc3c330300c0000030003c003300c
noncomputable def c29tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fc7c0f100fc700f1c00c43031003c4c0f1
noncomputable def c29tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c29tll c29tlr
noncomputable def c29trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f4003dc00f4f3f1f0fc433f1ccfc7f3f1
noncomputable def c29trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00ccc00ef003bc0fd003f700fd303f4c002
noncomputable def c29tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c29trl c29trr
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c29t⟩
theorem c29tll_closed : every (GhostNGram.checkLocal c29M c29S 2) c29tll.values = true := by
  decide +kernel
theorem c29tlr_closed : every (GhostNGram.checkLocal c29M c29S 2) c29tlr.values = true := by
  decide +kernel
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 2) c29tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c29tll c29tlr (by decide +kernel) c29tll_closed c29tlr_closed
theorem c29trl_closed : every (GhostNGram.checkLocal c29M c29S 2) c29trl.values = true := by
  decide +kernel
theorem c29trr_closed : every (GhostNGram.checkLocal c29M c29S 2) c29trr.values = true := by
  decide +kernel
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 2) c29tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c29trl c29trr (by decide +kernel) c29trl_closed c29trr_closed
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 2) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 787980467
noncomputable def c30tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb4c805675001622b3a930b188acea4c8c622b3a930002800040800000000401872800010066d600004000028008a4c
noncomputable def c30tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb460053e9da33600016268c380029950000002265400000022812d32014e9d234c8053a74a30e0000a040000113281
noncomputable def c30tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2425717352272) c30tll c30tlr
noncomputable def c30trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5a0ace9e50163674e344b18d9d38d18c63674e34631a0a7dcb1a336000a6b405a0a7dcb12c6829f72c4002d9d38d1
noncomputable def c30trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x23460002ddb8c6801598ea99a0002b4e2d180000e0c05a00006228c682b3a794b460053eed8d18014fbb4b1a005663a
noncomputable def c30tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 762904898021) c30trl c30trr
noncomputable def c30t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2423972511389) c30tl c30tr
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2b0053159c00200010000), (unpackWindows 14 3 5 0x28cdc6992d3318d0b1a00b48c6258c4058c68c2d19461c0028000), c30t⟩
theorem c30tll_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tll.values = true := by
  decide +kernel
theorem c30tlr_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tlr.values = true := by
  decide +kernel
theorem c30tl_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2425717352272) c30tll c30tlr (by decide +kernel) c30tll_closed c30tlr_closed
theorem c30trl_closed : every (GhostNGram.checkLocal c30M c30S 2) c30trl.values = true := by
  decide +kernel
theorem c30trr_closed : every (GhostNGram.checkLocal c30M c30S 2) c30trr.values = true := by
  decide +kernel
theorem c30tr_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 762904898021) c30trl c30trr (by decide +kernel) c30trl_closed c30trr_closed
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 2) c30t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2423972511389) c30tl c30tr (by decide +kernel) c30tl_closed c30tr_closed
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 791180467
noncomputable def c31tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x56becf83c000a2b3e0f00568acf83c000afb3e0f0002800883c000000004014728000100000a0001020002d9ef83c
noncomputable def c31tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15b67dad200568056b482b5a015ad20056becfb48015b6b3e0f21568002b48015a2b3ed20056dacfb48
noncomputable def c31tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 766310460) c31tlll c31tllr
noncomputable def c31tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x828e0000a04ad6dad6b482c2a013e190ad6bed6b48015a2b5ad20ad68ad6b48015afb5ad20056dad6b48
noncomputable def c31tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16b3de5400059ef7950000fb3de560a380027950000043ca040003def281000167bca040000008795
noncomputable def c31tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c31tlrl c31tlrr
noncomputable def c31tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 744868506440) c31tll c31tlr
noncomputable def c31trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2dad67b5015a2b59ed4002bed67b5015afb59ed4002d9f67b5016027e6aa4002dacf7b52c2a0159ed40028ad67b5
noncomputable def c31trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb6b49b04002bed26c1015afb49b040028ad26c1000b67bdb04b0a80526c1000b67c9b040568ad26c1
noncomputable def c31trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23314917301) c31trll c31trlr
noncomputable def c31trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2b60015a4f80585acf93e0160015a4f80580acf93e01602b3df5405800005228560000a4f80583ecf93e
noncomputable def c31trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2c140000e0c0585ad693e2b616b5a4f80583ed693e2b6167da4f80580ad693e2b602b5a4f8ad83ed693e
noncomputable def c31trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23716653374) c31trrl c31trrr
noncomputable def c31tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23314900673) c31trl c31trr
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 757256748189) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x5ad67dac2b5acfb0056b59efb3c567d9ef009e00200010000), (unpackWindows 7 3 5 0x585405800ad2c15051c0028000), c31t⟩
theorem c31tlll_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tlll.values = true := by
  decide +kernel
theorem c31tllr_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tllr.values = true := by
  decide +kernel
theorem c31tll_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 766310460) c31tlll c31tllr (by decide +kernel) c31tlll_closed c31tllr_closed
theorem c31tlrl_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tlrl.values = true := by
  decide +kernel
theorem c31tlrr_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tlrr.values = true := by
  decide +kernel
theorem c31tlr_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c31tlrl c31tlrr (by decide +kernel) c31tlrl_closed c31tlrr_closed
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 744868506440) c31tll c31tlr (by decide +kernel) c31tll_closed c31tlr_closed
theorem c31trll_closed : every (GhostNGram.checkLocal c31M c31S 2) c31trll.values = true := by
  decide +kernel
theorem c31trlr_closed : every (GhostNGram.checkLocal c31M c31S 2) c31trlr.values = true := by
  decide +kernel
theorem c31trl_closed : every (GhostNGram.checkLocal c31M c31S 2) c31trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23314917301) c31trll c31trlr (by decide +kernel) c31trll_closed c31trlr_closed
theorem c31trrl_closed : every (GhostNGram.checkLocal c31M c31S 2) c31trrl.values = true := by
  decide +kernel
theorem c31trrr_closed : every (GhostNGram.checkLocal c31M c31S 2) c31trrr.values = true := by
  decide +kernel
theorem c31trr_closed : every (GhostNGram.checkLocal c31M c31S 2) c31trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23716653374) c31trrl c31trrr (by decide +kernel) c31trrl_closed c31trrr_closed
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23314900673) c31trl c31trr (by decide +kernel) c31trl_closed c31trr_closed
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 2) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 757256748189) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 794380467
noncomputable def c32tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31c0c7ccc3f33fcc3033c0c0000c00f000ccc
noncomputable def c32tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f4ff1ffc403df3c43f103c70f133c73f1
noncomputable def c32tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c32tll c32tlr
noncomputable def c32trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00b3fd3ff7ffd33f7cfdf0f40fdc3f43fd
noncomputable def c32trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc033c0cf0f3c03b0cef008f02fc0b3ce
noncomputable def c32tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c32trl c32trr
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c32t⟩
theorem c32tll_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tll.values = true := by
  decide +kernel
theorem c32tlr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tlr.values = true := by
  decide +kernel
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c32tll c32tlr (by decide +kernel) c32tll_closed c32tlr_closed
theorem c32trl_closed : every (GhostNGram.checkLocal c32M c32S 1) c32trl.values = true := by
  decide +kernel
theorem c32trr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32trr.values = true := by
  decide +kernel
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c32trl c32trr (by decide +kernel) c32trl_closed c32trr_closed
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 797580467
noncomputable def c33tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7ccc3f33fcc3033c0c0000c00f000ccc
noncomputable def c33tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1c3c4cf130c7c3103c7cf1
noncomputable def c33tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c33tll c33tlr
noncomputable def c33trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff7cfd0ff73fd03f70fdc0f4c3df0f4cfd
noncomputable def c33trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3330cfc333ccf3cec00b00ec338033
noncomputable def c33tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c33trl c33trr
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c33t⟩
theorem c33tll_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tll.values = true := by
  decide +kernel
theorem c33tlr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tlr.values = true := by
  decide +kernel
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c33tll c33tlr (by decide +kernel) c33tll_closed c33tlr_closed
theorem c33trl_closed : every (GhostNGram.checkLocal c33M c33S 1) c33trl.values = true := by
  decide +kernel
theorem c33trr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33trr.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c33trl c33trr (by decide +kernel) c33trl_closed c33trr_closed
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 803980467
noncomputable def c34tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc3333ccc3f30c0c0000c00f003c0c
noncomputable def c34tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc7cf10fc70f1c0c4c3103c4cf1
noncomputable def c34tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c34tll c34tlr
noncomputable def c34trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f4c3dffc403dc0f7c3d
noncomputable def c34trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0fecffb002cff4ffdfff703e
noncomputable def c34tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c34trl c34trr
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c34t⟩
theorem c34tll_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tll.values = true := by
  decide +kernel
theorem c34tlr_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tlr.values = true := by
  decide +kernel
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c34tll c34tlr (by decide +kernel) c34tll_closed c34tlr_closed
theorem c34trl_closed : every (GhostNGram.checkLocal c34M c34S 1) c34trl.values = true := by
  decide +kernel
theorem c34trr_closed : every (GhostNGram.checkLocal c34M c34S 1) c34trr.values = true := by
  decide +kernel
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c34trl c34trr (by decide +kernel) c34trl_closed c34trr_closed
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 807180467
noncomputable def c35tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc3333ccc3f30c0c0000c00f003c0c
noncomputable def c35tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc7cf10fc70f1c0c4c3103c4cf1
noncomputable def c35tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c35tll c35tlr
noncomputable def c35trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f4c3dffc403dc0f7c3d
noncomputable def c35trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0fecffb002cff4ffdfff703e
noncomputable def c35tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c35trl c35trr
noncomputable def c35t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c35tl c35tr
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c35t⟩
theorem c35tll_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tll.values = true := by
  decide +kernel
theorem c35tlr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tlr.values = true := by
  decide +kernel
theorem c35tl_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c35tll c35tlr (by decide +kernel) c35tll_closed c35tlr_closed
theorem c35trl_closed : every (GhostNGram.checkLocal c35M c35S 1) c35trl.values = true := by
  decide +kernel
theorem c35trr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35trr.values = true := by
  decide +kernel
theorem c35tr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c35trl c35trr (by decide +kernel) c35trl_closed c35trr_closed
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c35tl c35tr (by decide +kernel) c35tl_closed c35tr_closed
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 810380467
noncomputable def c36tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31c0c7ccc3f33fcc3033c0c0000c00f000ccc
noncomputable def c36tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d30f4ff1ffc403df3c43f103c70f133c73f1
noncomputable def c36tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c36tll c36tlr
noncomputable def c36trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02f008ffdfff7002f3f43fd03f70fd33f73fd
noncomputable def c36trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccffefff803333fbcfe30fbc3ec3fb3fe
noncomputable def c36tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c36trl c36trr
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c36t⟩
theorem c36tll_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tll.values = true := by
  decide +kernel
theorem c36tlr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tlr.values = true := by
  decide +kernel
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c36tll c36tlr (by decide +kernel) c36tll_closed c36tlr_closed
theorem c36trl_closed : every (GhostNGram.checkLocal c36M c36S 1) c36trl.values = true := by
  decide +kernel
theorem c36trr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36trr.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c36trl c36trr (by decide +kernel) c36trl_closed c36trr_closed
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 823180467
noncomputable def c37tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc3333ccc3f30c0c0000c00f003c0c
noncomputable def c37tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc7cf10fc70f1c0c4c3103c4cf1
noncomputable def c37tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c37tll c37tlr
noncomputable def c37trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f4c3dffc403dc0f7c3d
noncomputable def c37trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0fecffb002cff4ffdfff703e
noncomputable def c37tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c37trl c37trr
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c37t⟩
theorem c37tll_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tll.values = true := by
  decide +kernel
theorem c37tlr_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tlr.values = true := by
  decide +kernel
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c37tll c37tlr (by decide +kernel) c37tll_closed c37tlr_closed
theorem c37trl_closed : every (GhostNGram.checkLocal c37M c37S 1) c37trl.values = true := by
  decide +kernel
theorem c37trr_closed : every (GhostNGram.checkLocal c37M c37S 1) c37trr.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c37trl c37trr (by decide +kernel) c37trl_closed c37trr_closed
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 829580467
noncomputable def c38tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7ccc3f33fcc3033c0c0000c00f000ccc
noncomputable def c38tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc4cf130c40f1c3c7cf1
noncomputable def c38tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c38tll c38tlr
noncomputable def c38trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff7cfd0ff73fd03f70fdc0f4c3df0f4cfd
noncomputable def c38trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcf3fec00b03ec3f8033
noncomputable def c38tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c38trl c38trr
noncomputable def c38t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c38tl c38tr
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c38t⟩
theorem c38tll_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tll.values = true := by
  decide +kernel
theorem c38tlr_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tlr.values = true := by
  decide +kernel
theorem c38tl_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c38tll c38tlr (by decide +kernel) c38tll_closed c38tlr_closed
theorem c38trl_closed : every (GhostNGram.checkLocal c38M c38S 1) c38trl.values = true := by
  decide +kernel
theorem c38trr_closed : every (GhostNGram.checkLocal c38M c38S 1) c38trr.values = true := by
  decide +kernel
theorem c38tr_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c38trl c38trr (by decide +kernel) c38trl_closed c38trr_closed
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c38tl c38tr (by decide +kernel) c38tl_closed c38tr_closed
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 1031180467
noncomputable def c39tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x954e6540002a732810000002a654000000228101620025582cd880095600000054ca04b4da553a4c000a002a930002a553a4ca59a00038900000000100000a0001422cde0009c18016800270e374da553a4c
noncomputable def c39tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb470000483a6e804aad39bc3000048301680001caa96681388f1b3780000c0805a012ab4e0168a9cf766966812a9c5000a04e234774b25539b5dd2c0025aa4b4b25539b5000a04aa7169ba2a73dd9
noncomputable def c39t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 776046941865) c39tl c39tr
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x2553025400280048000), (unpackWindows 10 3 5 0x2cde6e9b2d37ba58b4b537401694b340028000), c39t⟩
theorem c39tl_closed : every (GhostNGram.checkLocal c39M c39S 2) c39tl.values = true := by
  decide +kernel
theorem c39tr_closed : every (GhostNGram.checkLocal c39M c39S 2) c39tr.values = true := by
  decide +kernel
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 2) c39t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 776046941865) c39tl c39tr (by decide +kernel) c39tl_closed c39tr_closed
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 1037580467
noncomputable def c40tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f31000c433310c330ffc00c0303ccc3cf00fcc030f00c0c00000030003c300cfc0
noncomputable def c40tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0fcf0ff3c03cccf0ec00cf0cf3300380cfd30008333d00fc4003d0fcf4c30e
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c40t⟩
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 2) c40tl.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 2) c40tr.values = true := by
  decide +kernel
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 2) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 1043980467
noncomputable def c41tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f00fcc030f00f3c030300f0c00000030000f000ccc0
noncomputable def c41tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f10ccc43f31003c43ccc0c0303c0c0c3300031
noncomputable def c41tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65472) c41tll c41tlr
noncomputable def c41trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc0e30c08cf0230038c0020ccf43f3d033f4cc02
noncomputable def c41trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff3c03cf0cf3c0fcf033333c3b0033c30cf0f33
noncomputable def c41tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49934) c41trl c41trr
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c41t⟩
theorem c41tll_closed : every (GhostNGram.checkLocal c41M c41S 2) c41tll.values = true := by
  decide +kernel
theorem c41tlr_closed : every (GhostNGram.checkLocal c41M c41S 2) c41tlr.values = true := by
  decide +kernel
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 2) c41tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65472) c41tll c41tlr (by decide +kernel) c41tll_closed c41tlr_closed
theorem c41trl_closed : every (GhostNGram.checkLocal c41M c41S 2) c41trl.values = true := by
  decide +kernel
theorem c41trr_closed : every (GhostNGram.checkLocal c41M c41S 2) c41trr.values = true := by
  decide +kernel
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 2) c41tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49934) c41trl c41trr (by decide +kernel) c41trl_closed c41trr_closed
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 2) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 1047180467
noncomputable def c42tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f300c3c030300f0c033300fc003cc00f0000000030000f000ff00
noncomputable def c42tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33310fcc400310c0c43c310f03030cc33f00ffc00c0303ccc
noncomputable def c42tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62400) c42tll c42tlr
noncomputable def c42trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c08cf02033f4c00233008333d0fcf4303d00fc4003d0f0f400fd
noncomputable def c42trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f3c3fcf0f33c03cf0cf3c00cf0c3333038c30e33c3b0333
noncomputable def c42tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c42trl c42trr
noncomputable def c42t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c42tl c42tr
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c42t⟩
theorem c42tll_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tll.values = true := by
  decide +kernel
theorem c42tlr_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tlr.values = true := by
  decide +kernel
theorem c42tl_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62400) c42tll c42tlr (by decide +kernel) c42tll_closed c42tlr_closed
theorem c42trl_closed : every (GhostNGram.checkLocal c42M c42S 2) c42trl.values = true := by
  decide +kernel
theorem c42trr_closed : every (GhostNGram.checkLocal c42M c42S 2) c42trr.values = true := by
  decide +kernel
theorem c42tr_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c42trl c42trr (by decide +kernel) c42trl_closed c42trr_closed
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 2) c42t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c42tl c42tr (by decide +kernel) c42tl_closed c42tr_closed
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 1063180467
noncomputable def c43tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2c62a9ce9d2318aa73a74016200255a32d880095680162a9ce9d005a0009d38000a002a9332df0009d18000000004000028000508a65a0003c90002a553a4c
noncomputable def c43tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x234ca5539b5000a04aa714b4c80096a98d320025aa4b4ca5539b50000a9cca04000000a9958c62955e9d000000022810000054ca040002553995
noncomputable def c43tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 762530069108) c43tll c43tlr
noncomputable def c43trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5a2a73ee52c68a9cfb94058aafd8d12c62abf6346318aafd8d1016339f6344b18ce7d8d18d3204aaf34002813a8d1000b39f6346318ce7d8d1
noncomputable def c43trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1be300004832d1c000120cb1a2553cce8c68954f33a31a012acdecb7c0000c0805a000072a2c68955fb9631a2557ee5a65a04ea3e405a012acce
noncomputable def c43tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2412205522661) c43trl c43trr
noncomputable def c43t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2857899305413) c43tl c43tr
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x955d539a553025400280048000), (unpackWindows 12 3 5 0xcb7d1a64b4cc6342c6802d2318963101634cb40028000), c43t⟩
theorem c43tll_closed : every (GhostNGram.checkLocal c43M c43S 2) c43tll.values = true := by
  decide +kernel
theorem c43tlr_closed : every (GhostNGram.checkLocal c43M c43S 2) c43tlr.values = true := by
  decide +kernel
theorem c43tl_closed : every (GhostNGram.checkLocal c43M c43S 2) c43tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 762530069108) c43tll c43tlr (by decide +kernel) c43tll_closed c43tlr_closed
theorem c43trl_closed : every (GhostNGram.checkLocal c43M c43S 2) c43trl.values = true := by
  decide +kernel
theorem c43trr_closed : every (GhostNGram.checkLocal c43M c43S 2) c43trr.values = true := by
  decide +kernel
theorem c43tr_closed : every (GhostNGram.checkLocal c43M c43S 2) c43tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2412205522661) c43trl c43trr (by decide +kernel) c43trl_closed c43trr_closed
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 2) c43t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2857899305413) c43tl c43tr (by decide +kernel) c43tl_closed c43tr_closed
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 2432780467
noncomputable def c44tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c7c0c0000c003030031
noncomputable def c44tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c200cf002f3c403dc0f40c2
noncomputable def c44t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c44tl c44tr
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c44t⟩
theorem c44tl_closed : every (GhostNGram.checkLocal c44M c44S 1) c44tl.values = true := by
  decide +kernel
theorem c44tr_closed : every (GhostNGram.checkLocal c44M c44S 1) c44tr.values = true := by
  decide +kernel
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c44tl c44tr (by decide +kernel) c44tl_closed c44tr_closed
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 3712780467
noncomputable def c45tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c7c0c0000c003030031
noncomputable def c45tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c200cf002f3c403dc0f40c2
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c45t⟩
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tl.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tr.values = true := by
  decide +kernel
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 10112780467
noncomputable def c46tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c7c0c0000c003030031
noncomputable def c46tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c200cf002f3c403dc0f40c2
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c46t⟩
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tl.values = true := by
  decide +kernel
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tr.values = true := by
  decide +kernel
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 15232780467
noncomputable def c47tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c7c0c0000c003030031
noncomputable def c47tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0c200cf002f3c403dc0f40c2
noncomputable def c47t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c47tl c47tr
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c47t⟩
theorem c47tl_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tl.values = true := by
  decide +kernel
theorem c47tr_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tr.values = true := by
  decide +kernel
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c47tl c47tr (by decide +kernel) c47tl_closed c47tr_closed
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 8896780467
noncomputable def c48tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3d3000800f1000c40c31000f43f000c0303c0000000300003c003c0c
noncomputable def c48tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcc0fcf0cfcf0ff333fccc0f3333cf0c3333c0b0033c3ccf03f3
noncomputable def c48t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52226) c48tl c48tr
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c48t⟩
theorem c48tl_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tl.values = true := by
  decide +kernel
theorem c48tr_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tr.values = true := by
  decide +kernel
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 2) c48t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52226) c48tl c48tr (by decide +kernel) c48tl_closed c48tr_closed
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 11456780467
noncomputable def c49t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcc0fcf00fcf0033303cc33f33000800f1000f4300c000003000000c40f02
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c49t⟩
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 2) c49t.values = true := by
  decide +kernel
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 24256780467
noncomputable def c50t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff03ffcc0f303f0b00330cfcc00f1000f4300c000003000000c4c002
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c50t⟩
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 2) c50t.values = true := by
  decide +kernel
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 1100467
noncomputable def c51t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300203c403d30300003000031
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c51t⟩
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  decide +kernel
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 78060467
noncomputable def c52tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cc0c33330cc3c330300c0000030003c003300c
noncomputable def c52tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc4c0f1f03c400f1c00c43031cc0c700f1
noncomputable def c52tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c52tll c52tlr
noncomputable def c52trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303dfcfc4003dc00f733f130fc7c3f10cfc4f3f1
noncomputable def c52trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc000cc00ef003bc0fd003f700fd303f4c002
noncomputable def c52tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c52trl c52trr
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197617) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c52t⟩
theorem c52tll_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tll.values = true := by
  decide +kernel
theorem c52tlr_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tlr.values = true := by
  decide +kernel
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c52tll c52tlr (by decide +kernel) c52tll_closed c52tlr_closed
theorem c52trl_closed : every (GhostNGram.checkLocal c52M c52S 2) c52trl.values = true := by
  decide +kernel
theorem c52trr_closed : every (GhostNGram.checkLocal c52M c52S 2) c52trr.values = true := by
  decide +kernel
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c52trl c52trr (by decide +kernel) c52trl_closed c52trr_closed
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 2) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197617) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 142060467
noncomputable def c53tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cc0c33330cc3c330300c0000030003c003300c
noncomputable def c53tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc4c0f1f03c400f1c00c43031cc0c700f1
noncomputable def c53tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c53tll c53tlr
noncomputable def c53trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303dfcfc4003dc00f733f130fc7c3f10cfc4f3f1
noncomputable def c53trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc000cc00ef003bc0fd003f700fd303f4c002
noncomputable def c53tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c53trl c53trr
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197617) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c53t⟩
theorem c53tll_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tll.values = true := by
  decide +kernel
theorem c53tlr_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tlr.values = true := by
  decide +kernel
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c53tll c53tlr (by decide +kernel) c53tll_closed c53tlr_closed
theorem c53trl_closed : every (GhostNGram.checkLocal c53M c53S 2) c53trl.values = true := by
  decide +kernel
theorem c53trr_closed : every (GhostNGram.checkLocal c53M c53S 2) c53trr.values = true := by
  decide +kernel
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c53trl c53trr (by decide +kernel) c53trl_closed c53trr_closed
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 2) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197617) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 206060467
noncomputable def c54tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cc0c33330cc3c330300c0000030003c003300c
noncomputable def c54tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f1303c7c0f100fc400f1c00c43031cc0c700f1
noncomputable def c54tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c54tll c54tlr
noncomputable def c54trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303d000f7003d0c0f4f3f1f0fc433f1ccfc7f3f1
noncomputable def c54trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc000cc00ef00380002c03f4c0fdf03f4c002
noncomputable def c54tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c54trl c54trr
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c54t⟩
theorem c54tll_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tll.values = true := by
  decide +kernel
theorem c54tlr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tlr.values = true := by
  decide +kernel
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c54tll c54tlr (by decide +kernel) c54tll_closed c54tlr_closed
theorem c54trl_closed : every (GhostNGram.checkLocal c54M c54S 2) c54trl.values = true := by
  decide +kernel
theorem c54trr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54trr.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c54trl c54trr (by decide +kernel) c54trl_closed c54trr_closed
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 2) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 270060467
noncomputable def c55tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cc0c33330cc3c330300c0000030003c003300c
noncomputable def c55tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f1303c7c0f100fc400f1c00c43031cc0c700f1
noncomputable def c55tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c55tll c55tlr
noncomputable def c55trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303d000f7003d0c0f4f3f1f0fc433f1ccfc7f3f1
noncomputable def c55trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc000fc00e0000cc002c03f4c0fdf03f4c00e
noncomputable def c55tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c55trl c55trr
noncomputable def c55t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c55tl c55tr
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c55t⟩
theorem c55tll_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tll.values = true := by
  decide +kernel
theorem c55tlr_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tlr.values = true := by
  decide +kernel
theorem c55tl_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c55tll c55tlr (by decide +kernel) c55tll_closed c55tlr_closed
theorem c55trl_closed : every (GhostNGram.checkLocal c55M c55S 2) c55trl.values = true := by
  decide +kernel
theorem c55trr_closed : every (GhostNGram.checkLocal c55M c55S 2) c55trr.values = true := by
  decide +kernel
theorem c55tr_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c55trl c55trr (by decide +kernel) c55trl_closed c55trr_closed
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 2) c55t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c55tl c55tr (by decide +kernel) c55tl_closed c55tr_closed
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 398060467
noncomputable def c56t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc000cc00230038303d00fc4003d003f430310c33000313c00000003000030000c03000f1
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c56t⟩
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 2) c56t.values = true := by
  decide +kernel
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 526060467
noncomputable def c57t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3000330008c00e0c0f403f1000f400fd0c0c430cc000c4f0000000030000c03000f1
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c57t⟩
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 2) c57t.values = true := by
  decide +kernel
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 718060467
noncomputable def c58tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cc0c33330cc3c330300c0000030003c003300c
noncomputable def c58tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc4c0f1f03c400f1c00c43031cc0c700f1
noncomputable def c58tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c58tll c58tlr
noncomputable def c58trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303dfcfc4003dc00f733f130fc7c3f10cfc4f3f1
noncomputable def c58trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00ccc00ef003bc0fd003f700fd303f4c002
noncomputable def c58tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c58trl c58trr
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197617) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c58t⟩
theorem c58tll_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tll.values = true := by
  decide +kernel
theorem c58tlr_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tlr.values = true := by
  decide +kernel
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c58tll c58tlr (by decide +kernel) c58tll_closed c58tlr_closed
theorem c58trl_closed : every (GhostNGram.checkLocal c58M c58S 2) c58trl.values = true := by
  decide +kernel
theorem c58trr_closed : every (GhostNGram.checkLocal c58M c58S 2) c58trr.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c58trl c58trr (by decide +kernel) c58trl_closed c58trr_closed
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 2) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197617) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 782060467
noncomputable def c59tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cc0c33330cc3c330300c0000030003c003300c
noncomputable def c59tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc4c0f1f03c400f1c00c43031cc0c700f1
noncomputable def c59tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c59tll c59tlr
noncomputable def c59trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303dfcfc4003dc00f733f130fc7c3f10cfc4f3f1
noncomputable def c59trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00ccc00ef003bc0fd003f700fd303f4c002
noncomputable def c59tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c59trl c59trr
noncomputable def c59t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197617) c59tl c59tr
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c59t⟩
theorem c59tll_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tll.values = true := by
  decide +kernel
theorem c59tlr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tlr.values = true := by
  decide +kernel
theorem c59tl_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c59tll c59tlr (by decide +kernel) c59tll_closed c59tlr_closed
theorem c59trl_closed : every (GhostNGram.checkLocal c59M c59S 2) c59trl.values = true := by
  decide +kernel
theorem c59trr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59trr.values = true := by
  decide +kernel
theorem c59tr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c59trl c59trr (by decide +kernel) c59trl_closed c59trr_closed
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 2) c59t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197617) c59tl c59tr (by decide +kernel) c59tl_closed c59tr_closed
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 846060467
noncomputable def c60tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cc0c33330cc3c330300c0000030003c003300c
noncomputable def c60tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f1303c7c0f100fc400f1c00c43031cc0c700f1
noncomputable def c60tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c60tll c60tlr
noncomputable def c60trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303d000f7003d0c0f4f3f1f0fc433f1ccfc7f3f1
noncomputable def c60trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00ccc00ef0038c002c03f4c0fdf03f43002
noncomputable def c60tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c60trl c60trr
noncomputable def c60t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c60tl c60tr
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c60t⟩
theorem c60tll_closed : every (GhostNGram.checkLocal c60M c60S 2) c60tll.values = true := by
  decide +kernel
theorem c60tlr_closed : every (GhostNGram.checkLocal c60M c60S 2) c60tlr.values = true := by
  decide +kernel
theorem c60tl_closed : every (GhostNGram.checkLocal c60M c60S 2) c60tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c60tll c60tlr (by decide +kernel) c60tll_closed c60tlr_closed
theorem c60trl_closed : every (GhostNGram.checkLocal c60M c60S 2) c60trl.values = true := by
  decide +kernel
theorem c60trr_closed : every (GhostNGram.checkLocal c60M c60S 2) c60trr.values = true := by
  decide +kernel
theorem c60tr_closed : every (GhostNGram.checkLocal c60M c60S 2) c60tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c60trl c60trr (by decide +kernel) c60trl_closed c60trr_closed
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 2) c60t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c60tl c60tr (by decide +kernel) c60tl_closed c60tr_closed
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 910060467
noncomputable def c61tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc730cc3c333f0cc0c033300c0000030003c00030cc
noncomputable def c61tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f1f03c403f1c0fc700f10c0c73031003c4c0f1
noncomputable def c61tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c61tll c61tlr
noncomputable def c61trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfdc00f4303dcc0f7f3f10cfc733f13cfc4003d
noncomputable def c61trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f033c00cc30333c0ccc00e303f7c0fd3000bc00e
noncomputable def c61tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c61trl c61trr
noncomputable def c61t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246769) c61tl c61tr
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c61t⟩
theorem c61tll_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tll.values = true := by
  decide +kernel
theorem c61tlr_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tlr.values = true := by
  decide +kernel
theorem c61tl_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c61tll c61tlr (by decide +kernel) c61tll_closed c61tlr_closed
theorem c61trl_closed : every (GhostNGram.checkLocal c61M c61S 2) c61trl.values = true := by
  decide +kernel
theorem c61trr_closed : every (GhostNGram.checkLocal c61M c61S 2) c61trr.values = true := by
  decide +kernel
theorem c61tr_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c61trl c61trr (by decide +kernel) c61trl_closed c61trr_closed
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 2) c61t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246769) c61tl c61tr (by decide +kernel) c61tl_closed c61tr_closed
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 1038060467
noncomputable def c62tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf00fcc030f00c0c00000030003c000f0c0
noncomputable def c62tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc430310ccc43ccc3ff00300c0c3300031
noncomputable def c62tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53184) c62tll c62tlr
noncomputable def c62tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3fcf0cf3c0fcf003330c38cf0ec03ccc002003f40cfd0ccf403f1000f4303d0fcf4c00e
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c62t⟩
theorem c62tll_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tll.values = true := by
  decide +kernel
theorem c62tlr_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tlr.values = true := by
  decide +kernel
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53184) c62tll c62tlr (by decide +kernel) c62tll_closed c62tlr_closed
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tr.values = true := by
  decide +kernel
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 2) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 1102060467
noncomputable def c63tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303c7c0f1cc0c400310c0c400f13c333300c0c330f0000000030000c033f0cc
noncomputable def c63tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf003b003330008c0fdf03f4c00ecc0f4003d0c0f4f3f10cfc733f1fcfc400fd
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c63t⟩
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tl.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tr.values = true := by
  decide +kernel
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 2) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 1166060467
noncomputable def c64tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc030f3c03ff00f0c00000030003c000fcc0
noncomputable def c64tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf400f100fc433310f33000310c0c43f31
noncomputable def c64tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c64tll c64tlr
noncomputable def c64tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3fcf0cf3c0fcf003330c38cf0ec03cccfc230308c3c2033f4333d0fcf400fd30008c00e
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c64t⟩
theorem c64tll_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tll.values = true := by
  decide +kernel
theorem c64tlr_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tlr.values = true := by
  decide +kernel
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c64tll c64tlr (by decide +kernel) c64tll_closed c64tlr_closed
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tr.values = true := by
  decide +kernel
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 2) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 286060467
noncomputable def c65tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x31c00c730cc3c333f0cc0c033300c0000030003c00030cc
noncomputable def c65tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc703f130fc7c3f1303c7c0f1cc0c400f1c03c403f1
noncomputable def c65tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c65tll c65tlr
noncomputable def c65trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03f400fdc03f4c0fdc00f4303d3cfc7f3f1000f7303d
noncomputable def c65trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc00c3003cc00cf003c000cc0033003bc00e0000fc003
noncomputable def c65tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c65trl c65trr
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c65t⟩
theorem c65tll_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tll.values = true := by
  decide +kernel
theorem c65tlr_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tlr.values = true := by
  decide +kernel
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c65tll c65tlr (by decide +kernel) c65tll_closed c65tlr_closed
theorem c65trl_closed : every (GhostNGram.checkLocal c65M c65S 2) c65trl.values = true := by
  decide +kernel
theorem c65trr_closed : every (GhostNGram.checkLocal c65M c65S 2) c65trr.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c65trl c65trr (by decide +kernel) c65trl_closed c65trr_closed
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 2) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 542060467
noncomputable def c66tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100c4c3103c4c0c0000c00f000ccc
noncomputable def c66tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300f00e000f00230f40fd000800e
noncomputable def c66t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c66tl c66tr
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c66t⟩
theorem c66tl_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tl.values = true := by
  decide +kernel
theorem c66tr_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tr.values = true := by
  decide +kernel
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c66tl c66tr (by decide +kernel) c66tl_closed c66tr_closed
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 926060467
noncomputable def c67tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c400310c0c4300c0000030003c00030cc
noncomputable def c67tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0cc30333c0ccc002000f4303d003f4c00e
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c67t⟩
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tl.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tr.values = true := by
  decide +kernel
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 2) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 1182060467
noncomputable def c68tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf10cc4f3100c4f0c3330c31f303f003303c000000c003c00c0c
noncomputable def c68tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cc333cc3b0c2c0380cecc080fdc00833d00f4c3d3cf40c2
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c68t⟩
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tl.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tr.values = true := by
  decide +kernel
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 110060467
noncomputable def c69tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf100fc43031fc3300031cc0c4300c0c330300000000c0003c000f0cc
noncomputable def c69tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c03ecc00cc002303f7c0fd300f8303dcc0f7f3f1ccfc4f3f1000f400fd
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c69t⟩
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tl.values = true := by
  decide +kernel
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tr.values = true := by
  decide +kernel
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 2) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 238060467
noncomputable def c70tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f10cfc73031000c43031003c430cc3c330f0000000030000c033f0cc
noncomputable def c70tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00fb3003f03f4c002300fb303d003f4003d3cfc7f3f10c0f4c0fd
noncomputable def c70t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c70tl c70tr
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c70t⟩
theorem c70tl_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tl.values = true := by
  decide +kernel
theorem c70tr_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tr.values = true := by
  decide +kernel
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 2) c70t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c70tl c70tr (by decide +kernel) c70tl_closed c70tr_closed
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 302060467
noncomputable def c71tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc730cc3c333f0cc0c033300c0000030003c00030cc
noncomputable def c71tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f1f03c403f1c0fc700f10c0c73031003c4c0f1
noncomputable def c71tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c71tll c71tlr
noncomputable def c71trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfdc00f4303dcc0f7f3f10cfc733f13cfc4003d
noncomputable def c71trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330030000f00033000cc03e303f7c0fd3000bc03e
noncomputable def c71tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c71trl c71trr
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246769) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c71t⟩
theorem c71tll_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tll.values = true := by
  decide +kernel
theorem c71tlr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tlr.values = true := by
  decide +kernel
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c71tll c71tlr (by decide +kernel) c71tll_closed c71tlr_closed
theorem c71trl_closed : every (GhostNGram.checkLocal c71M c71S 2) c71trl.values = true := by
  decide +kernel
theorem c71trr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71trr.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c71trl c71trr (by decide +kernel) c71trl_closed c71trr_closed
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 2) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246769) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 558060467
noncomputable def c72t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3300330008c03e0c0f403f1000f400fd0c0c430cc000c4f0000000030000c03000f1
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c72t⟩
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 2) c72t.values = true := by
  decide +kernel
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 750060467
noncomputable def c73tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f10cfc73031000c43031003c430cc3c330f0000000030000c033f0cc
noncomputable def c73tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00fb3033f03f4c002300fb303d003f4003d3cfc7f3f10c0f4c0fd
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c73t⟩
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tl.values = true := by
  decide +kernel
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tr.values = true := by
  decide +kernel
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 2) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part047
