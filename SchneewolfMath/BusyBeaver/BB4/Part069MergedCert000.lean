import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part069
noncomputable def c0M : Machine 4 := unpackMachine4 771559527
noncomputable def c0tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x343331cccc73031000c4303100cc4033c000f3003c03300000000300c0c033303033c
noncomputable def c0tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333ccc0f3033ccc033333380033003ccc0ce0330800ceccc37300d00c34330d003080cce
noncomputable def c0t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c0tl c0tr
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c0t⟩
theorem c0tl_closed : every (GhostNGram.checkLocal c0M c0S 2) c0tl.values = true := by
  decide +kernel
theorem c0tr_closed : every (GhostNGram.checkLocal c0M c0S 2) c0tr.values = true := by
  decide +kernel
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 2) c0t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c0tl c0tr (by decide +kernel) c0tl_closed c0tr_closed
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 787559207
noncomputable def c1tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c433f10ccc43f310c3c43031030c40f00000000300000c43c31
noncomputable def c1tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33303ccc0fce000cc0c33003380cce000340c0d0030803ce
noncomputable def c1t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c1tl c1tr
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c1t⟩
theorem c1tl_closed : every (GhostNGram.checkLocal c1M c1S 2) c1tl.values = true := by
  decide +kernel
theorem c1tr_closed : every (GhostNGram.checkLocal c1M c1S 2) c1tr.values = true := by
  decide +kernel
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 2) c1t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c1tl c1tr (by decide +kernel) c1tl_closed c1tr_closed
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 790759207
noncomputable def c2tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc34330d00034300dcc03403310ccc43031000000031cc0c73331
noncomputable def c2tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33ccccf3300cc00f3303cc0cce3333800ce003080cc2303380033
noncomputable def c2t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c2tl c2tr
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2t⟩
theorem c2tl_closed : every (GhostNGram.checkLocal c2M c2S 2) c2tl.values = true := by
  decide +kernel
theorem c2tr_closed : every (GhostNGram.checkLocal c2M c2S 2) c2tr.values = true := by
  decide +kernel
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 2) c2t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c2tl c2tr (by decide +kernel) c2tl_closed c2tr_closed
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 2073959207
noncomputable def c3t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f03083c2033800d0334c31000003103c4302
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3t⟩
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  decide +kernel
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 14873959207
noncomputable def c4t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc3c20c080c203380f100340310000c0030c40cd
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c4t⟩
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  decide +kernel
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 2099559207
noncomputable def c5tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3031000c70031300c703c000003000000f00c3c0
noncomputable def c5tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0d300340f0dc3c34000dc3cc4cf310fcc7000d
noncomputable def c5tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c5tll c5tlr
noncomputable def c5trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc20330b0cc233308c0c20f33400c2c030830c2
noncomputable def c5trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0f00fcf03f33003c0033c03f80cfec33fb0033
noncomputable def c5tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c5trl c5trr
noncomputable def c5t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c5tl c5tr
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0xccc00), c5t⟩
theorem c5tll_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tll.values = true := by
  decide +kernel
theorem c5tlr_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tlr.values = true := by
  decide +kernel
theorem c5tl_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c5tll c5tlr (by decide +kernel) c5tll_closed c5tlr_closed
theorem c5trl_closed : every (GhostNGram.checkLocal c5M c5S 2) c5trl.values = true := by
  decide +kernel
theorem c5trr_closed : every (GhostNGram.checkLocal c5M c5S 2) c5trr.values = true := by
  decide +kernel
theorem c5tr_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c5trl c5trr (by decide +kernel) c5trl_closed c5trr_closed
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 2) c5t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c5tl c5tr (by decide +kernel) c5tl_closed c5tr_closed
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 3379559207
noncomputable def c6tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c4cf10cc73313cc4031c0c73c000003c03f00c31
noncomputable def c6tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cd3f34f0d0334ccd303430d3fc400dc03730d
noncomputable def c6tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c6tll c6tlr
noncomputable def c6trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf333cff8033c0cc0fec3f83c2c308cc2cf083fe
noncomputable def c6trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f30f033f0cf003f00fc3cc3f3cfcc30f
noncomputable def c6tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c6trl c6trr
noncomputable def c6t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c6tl c6tr
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c6t⟩
theorem c6tll_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tll.values = true := by
  decide +kernel
theorem c6tlr_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tlr.values = true := by
  decide +kernel
theorem c6tl_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c6tll c6tlr (by decide +kernel) c6tll_closed c6tlr_closed
theorem c6trl_closed : every (GhostNGram.checkLocal c6M c6S 1) c6trl.values = true := by
  decide +kernel
theorem c6trr_closed : every (GhostNGram.checkLocal c6M c6S 1) c6trr.values = true := by
  decide +kernel
theorem c6tr_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c6trl c6trr (by decide +kernel) c6trl_closed c6trr_closed
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c6tl c6tr (by decide +kernel) c6tl_closed c6tr_closed
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 4659559207
noncomputable def c7tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3103c4331c0c4c31ccc73c03f030c000000c00f00031
noncomputable def c7tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcd0008ccd3c340cd0f34c0d0c3400d0fc4ff1c03730d
noncomputable def c7tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c7tll c7tlr
noncomputable def c7trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c0cc3fe03fb0fecffb3c200f8cc2030b0c20f0833e
noncomputable def c7trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c0cf0c3f30fc33f3f3003f0f3cccc0f30fcf00f
noncomputable def c7tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c7trl c7trr
noncomputable def c7t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c7tl c7tr
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c7t⟩
theorem c7tll_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tll.values = true := by
  decide +kernel
theorem c7tlr_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tlr.values = true := by
  decide +kernel
theorem c7tl_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c7tll c7tlr (by decide +kernel) c7tll_closed c7tlr_closed
theorem c7trl_closed : every (GhostNGram.checkLocal c7M c7S 1) c7trl.values = true := by
  decide +kernel
theorem c7trr_closed : every (GhostNGram.checkLocal c7M c7S 1) c7trr.values = true := by
  decide +kernel
theorem c7tr_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c7trl c7trr (by decide +kernel) c7trl_closed c7trr_closed
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c7tl c7tr (by decide +kernel) c7tl_closed c7tr_closed
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 5939559207
noncomputable def c8tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc4c310cc73313f0003100003c0cf03031
noncomputable def c8tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x308f0d3334fcd303430d3fc400dc03730d
noncomputable def c8tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c8tll c8tlr
noncomputable def c8trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf0330ccf3330ffb3fe33080fec3f8033
noncomputable def c8trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cfc03c30f0fcf3f3003f30f
noncomputable def c8tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c8trl c8trr
noncomputable def c8t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c8tl c8tr
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c8t⟩
theorem c8tll_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tll.values = true := by
  decide +kernel
theorem c8tlr_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tlr.values = true := by
  decide +kernel
theorem c8tl_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c8tll c8tlr (by decide +kernel) c8tll_closed c8tlr_closed
theorem c8trl_closed : every (GhostNGram.checkLocal c8M c8S 1) c8trl.values = true := by
  decide +kernel
theorem c8trr_closed : every (GhostNGram.checkLocal c8M c8S 1) c8trr.values = true := by
  decide +kernel
theorem c8tr_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c8trl c8trr (by decide +kernel) c8trl_closed c8trr_closed
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c8tl c8tr (by decide +kernel) c8tl_closed c8tr_closed
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 8499559207
noncomputable def c9tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4031c0c4c310f033c00000c003c00fc0
noncomputable def c9tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d303430dcc3400d3cc4cf13fc700d
noncomputable def c9tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c9tll c9tlr
noncomputable def c9trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc3fecff803333080fe3f340c2c30b0fe
noncomputable def c9trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33c3f3cccc0f3c3cf3f3
noncomputable def c9tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c9trl c9trr
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c9t⟩
theorem c9tll_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tll.values = true := by
  decide +kernel
theorem c9tlr_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tlr.values = true := by
  decide +kernel
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c9tll c9tlr (by decide +kernel) c9tll_closed c9tlr_closed
theorem c9trl_closed : every (GhostNGram.checkLocal c9M c9S 1) c9trl.values = true := by
  decide +kernel
theorem c9trr_closed : every (GhostNGram.checkLocal c9M c9S 1) c9trr.values = true := by
  decide +kernel
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c9trl c9trr (by decide +kernel) c9trl_closed c9trr_closed
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 9779559207
noncomputable def c10tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3331c0c4c310cc4fc000003c0cf00031
noncomputable def c10tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd0c3730d3c3700d33c4ff10034c0d
noncomputable def c10tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c10tll c10tlr
noncomputable def c10trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330ffb3fe00cc0fe030b0c2330b0fe
noncomputable def c10trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33c3f3cccc0f3c3cf3f3
noncomputable def c10tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c10trl c10trr
noncomputable def c10t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c10tl c10tr
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c10t⟩
theorem c10tll_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tll.values = true := by
  decide +kernel
theorem c10tlr_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tlr.values = true := by
  decide +kernel
theorem c10tl_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c10tll c10tlr (by decide +kernel) c10tll_closed c10tlr_closed
theorem c10trl_closed : every (GhostNGram.checkLocal c10M c10S 1) c10trl.values = true := by
  decide +kernel
theorem c10trr_closed : every (GhostNGram.checkLocal c10M c10S 1) c10trr.values = true := by
  decide +kernel
theorem c10tr_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c10trl c10trr (by decide +kernel) c10trl_closed c10trr_closed
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c10tl c10tr (by decide +kernel) c10tl_closed c10tr_closed
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 11059559207
noncomputable def c11tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f133c43f103c73313cc70f130c4031c0c73c000003c03f00331
noncomputable def c11tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xb002cf34ccd0f34fcd033730d3c34c0d003700d0c370cd
noncomputable def c11tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c11tll c11tlr
noncomputable def c11trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8033c3f8fc203f83fe0f0b0c23308f020c0b302030b3c2
noncomputable def c11trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf033c30fcc3f0cf003c3f3cfcc0f30ccf333c3cf00f
noncomputable def c11tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c11trl c11trr
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c11t⟩
theorem c11tll_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tll.values = true := by
  decide +kernel
theorem c11tlr_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tlr.values = true := by
  decide +kernel
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c11tll c11tlr (by decide +kernel) c11tll_closed c11tlr_closed
theorem c11trl_closed : every (GhostNGram.checkLocal c11M c11S 1) c11trl.values = true := by
  decide +kernel
theorem c11trr_closed : every (GhostNGram.checkLocal c11M c11S 1) c11trr.values = true := by
  decide +kernel
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c11trl c11trr (by decide +kernel) c11trl_closed c11trr_closed
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 14899559207
noncomputable def c12tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3031ccf000031c00c703c000003300000f00c3c0
noncomputable def c12tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0d300340f0dc3c34000dc3cc4cf310fcc7000d
noncomputable def c12tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c12tll c12tlr
noncomputable def c12trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfec3308ccc20f308c0c20f33400c2c03080cc2
noncomputable def c12trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cff03f3300ff0033033fb0cfe000cc03f3
noncomputable def c12tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196862) c12trl c12trr
noncomputable def c12t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c12tl c12tr
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0xccc00), c12t⟩
theorem c12tll_closed : every (GhostNGram.checkLocal c12M c12S 2) c12tll.values = true := by
  decide +kernel
theorem c12tlr_closed : every (GhostNGram.checkLocal c12M c12S 2) c12tlr.values = true := by
  decide +kernel
theorem c12tl_closed : every (GhostNGram.checkLocal c12M c12S 2) c12tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c12tll c12tlr (by decide +kernel) c12tll_closed c12tlr_closed
theorem c12trl_closed : every (GhostNGram.checkLocal c12M c12S 2) c12trl.values = true := by
  decide +kernel
theorem c12trr_closed : every (GhostNGram.checkLocal c12M c12S 2) c12trr.values = true := by
  decide +kernel
theorem c12tr_closed : every (GhostNGram.checkLocal c12M c12S 2) c12tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196862) c12trl c12trr (by decide +kernel) c12trl_closed c12trr_closed
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 2) c12t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c12tl c12tr (by decide +kernel) c12tl_closed c12tr_closed
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 16179559207
noncomputable def c13tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3331c0c4c310cc4fc000003c0cf00031
noncomputable def c13tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd0c3730d3c3700d33c4ff10034c0d
noncomputable def c13tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c13tll c13tlr
noncomputable def c13trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330ffb3fe00cc0fe030b0c2330b0fe
noncomputable def c13trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff33fc3fc3f3cccc0f3c3cf3f3
noncomputable def c13tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c13trl c13trr
noncomputable def c13t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c13tl c13tr
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c13t⟩
theorem c13tll_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tll.values = true := by
  decide +kernel
theorem c13tlr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tlr.values = true := by
  decide +kernel
theorem c13tl_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c13tll c13tlr (by decide +kernel) c13tll_closed c13tlr_closed
theorem c13trl_closed : every (GhostNGram.checkLocal c13M c13S 1) c13trl.values = true := by
  decide +kernel
theorem c13trr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13trr.values = true := by
  decide +kernel
theorem c13tr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c13trl c13trr (by decide +kernel) c13trl_closed c13trr_closed
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c13tl c13tr (by decide +kernel) c13tl_closed c13tr_closed
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 17459559207
noncomputable def c14tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f3133cc43031c00c4c03103cc433c0ccf0303c00000003c030f000031
noncomputable def c14tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf33430023033430cd333340f0dc3c37000dcfcc4000d30034cf0d
noncomputable def c14tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c14tll c14tlr
noncomputable def c14trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0b33c2333083cc2cf30b30c203308c0c20030b00c20c30b0cc2
noncomputable def c14trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cfccf3fc0fcf003f300fc0033c00cf0cfec03f80cfe333f803f3
noncomputable def c14tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c14trl c14trr
noncomputable def c14t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c14tl c14tr
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 5 3 2 0x330ccc00), c14t⟩
theorem c14tll_closed : every (GhostNGram.checkLocal c14M c14S 2) c14tll.values = true := by
  decide +kernel
theorem c14tlr_closed : every (GhostNGram.checkLocal c14M c14S 2) c14tlr.values = true := by
  decide +kernel
theorem c14tl_closed : every (GhostNGram.checkLocal c14M c14S 2) c14tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c14tll c14tlr (by decide +kernel) c14tll_closed c14tlr_closed
theorem c14trl_closed : every (GhostNGram.checkLocal c14M c14S 2) c14trl.values = true := by
  decide +kernel
theorem c14trr_closed : every (GhostNGram.checkLocal c14M c14S 2) c14trr.values = true := by
  decide +kernel
theorem c14tr_closed : every (GhostNGram.checkLocal c14M c14S 2) c14tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c14trl c14trr (by decide +kernel) c14trl_closed c14trr_closed
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 2) c14t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c14tl c14tr (by decide +kernel) c14tl_closed c14tr_closed
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 21299559207
noncomputable def c15tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc703130c4331cf00fc00000cc00f00031
noncomputable def c15tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd0c3730d3c3700d33c4ff10034c0d
noncomputable def c15tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c15tll c15tlr
noncomputable def c15trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330ffb3fe00cc0fe030b0c2330b0fe
noncomputable def c15trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff33fc3fc3f3cccc0f3c3cf3f3
noncomputable def c15tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c15trl c15trr
noncomputable def c15t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c15tl c15tr
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c15t⟩
theorem c15tll_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tll.values = true := by
  decide +kernel
theorem c15tlr_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tlr.values = true := by
  decide +kernel
theorem c15tl_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c15tll c15tlr (by decide +kernel) c15tll_closed c15tlr_closed
theorem c15trl_closed : every (GhostNGram.checkLocal c15M c15S 1) c15trl.values = true := by
  decide +kernel
theorem c15trr_closed : every (GhostNGram.checkLocal c15M c15S 1) c15trr.values = true := by
  decide +kernel
theorem c15tr_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c15trl c15trr (by decide +kernel) c15trl_closed c15trr_closed
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c15tl c15tr (by decide +kernel) c15tl_closed c15tr_closed
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 22579559207
noncomputable def c16tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3331c0c4c310cc4fc000003c0cf00031
noncomputable def c16tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd0c3730d3c3700d33c4ff10034c0d
noncomputable def c16tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c16tll c16tlr
noncomputable def c16trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330ffb3fe00cc0fe030b0c2330b0fe
noncomputable def c16trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff33fc3fc3f3cccc0f3c3cf3f3
noncomputable def c16tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c16trl c16trr
noncomputable def c16t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c16tl c16tr
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c16t⟩
theorem c16tll_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tll.values = true := by
  decide +kernel
theorem c16tlr_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tlr.values = true := by
  decide +kernel
theorem c16tl_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c16tll c16tlr (by decide +kernel) c16tll_closed c16tlr_closed
theorem c16trl_closed : every (GhostNGram.checkLocal c16M c16S 1) c16trl.values = true := by
  decide +kernel
theorem c16trr_closed : every (GhostNGram.checkLocal c16M c16S 1) c16trr.values = true := by
  decide +kernel
theorem c16tr_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c16trl c16trr (by decide +kernel) c16trl_closed c16trr_closed
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c16tl c16tr (by decide +kernel) c16tl_closed c16tr_closed
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 23859559207
noncomputable def c17tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c4ff10cc73313cc4031c0c73c000003c03f00c31
noncomputable def c17tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f340c233343cdcf34f0d033430dc034c0dcc370cd
noncomputable def c17tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c17tll c17tlr
noncomputable def c17trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf333cff8033c0cc0fec3fb3c233083c23f083fe
noncomputable def c17trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff33f03ff0ff00ff03fc3cc3f3cfcc33f
noncomputable def c17tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c17trl c17trr
noncomputable def c17t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c17tl c17tr
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c17t⟩
theorem c17tll_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tll.values = true := by
  decide +kernel
theorem c17tlr_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tlr.values = true := by
  decide +kernel
theorem c17tl_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c17tll c17tlr (by decide +kernel) c17tll_closed c17tlr_closed
theorem c17trl_closed : every (GhostNGram.checkLocal c17M c17S 1) c17trl.values = true := by
  decide +kernel
theorem c17trr_closed : every (GhostNGram.checkLocal c17M c17S 1) c17trr.values = true := by
  decide +kernel
theorem c17tr_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c17trl c17trr (by decide +kernel) c17trl_closed c17trr_closed
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c17tl c17tr (by decide +kernel) c17tl_closed c17tr_closed
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 25139559207
noncomputable def c18tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5e165dc31340031770655c2e600038f40001770a9962e600038f4cc59770c4d00000008a067c4800028133160000a058b980bb8700000000040000300bb830c2e602ee1c00030002615
noncomputable def c18tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3316003e76d785800f9db62f002ed70f0bb0000797019802ed70f0bc00bb5c30198000162c0660005dae5cf8000120c0006e153025e160016db400000453025cf800176998bb0000797
noncomputable def c18t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 877649746797) c18tl c18tr
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xbb2ee000140010000), (unpackWindows 10 3 5 0x173e617862f185cd8b980cc5e16662c0030000), c18t⟩
theorem c18tl_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tl.values = true := by
  decide +kernel
theorem c18tr_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tr.values = true := by
  decide +kernel
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 2) c18t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 877649746797) c18tl c18tr (by decide +kernel) c18tl_closed c18tr_closed
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 2105959207
noncomputable def c19t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c203f803300340cd000003130c40c2
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c19t⟩
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  decide +kernel
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 14905959207
noncomputable def c20t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc0c20f080fe30c400d0000c0000c40cd
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c20t⟩
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  decide +kernel
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 2109159207
noncomputable def c21tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc308ccdf3340c230c400d0000031c0c700d
noncomputable def c21tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fcfccff3ffcc033f3080fec3f83f3
noncomputable def c21t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c21tl c21tr
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c21t⟩
theorem c21tl_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tl.values = true := by
  decide +kernel
theorem c21tr_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tr.values = true := by
  decide +kernel
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c21tl c21tr (by decide +kernel) c21tl_closed c21tr_closed
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 8509159207
noncomputable def c22t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3c03c0c203f803330c400d0000c0000c4ccd
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c22t⟩
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  decide +kernel
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 14909159207
noncomputable def c23tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30b00d3337ccdc0c4c310000c0000c400d
noncomputable def c23tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ff3f33fcfff3c3f8033330bcc203f83f3
noncomputable def c23t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c23tl c23tr
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c23t⟩
theorem c23tl_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tl.values = true := by
  decide +kernel
theorem c23tr_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tr.values = true := by
  decide +kernel
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c23tl c23tr (by decide +kernel) c23tl_closed c23tr_closed
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 21309159207
noncomputable def c24tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccdfc34ccdcc34c0d0c34f0d003703130c7cc00000cc000c700d
noncomputable def c24tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcf03fcfcf0f30fccff3c0cf0fe00cfcc2c308cc203f80f3
noncomputable def c24t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c24tl c24tr
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c24t⟩
theorem c24tl_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tl.values = true := by
  decide +kernel
theorem c24tr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tr.values = true := by
  decide +kernel
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c24tl c24tr (by decide +kernel) c24tl_closed c24tr_closed
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 1024359207
noncomputable def c25t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f303080330ccc33100343c000000c000c430d
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c25t⟩
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  decide +kernel
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 2368359207
noncomputable def c26t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03083c200cc00d000003103c40cd
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c26t⟩
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  decide +kernel
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 4928359207
noncomputable def c27t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c20f0803300340cd000003103c4002
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c27t⟩
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  decide +kernel
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 15168359207
noncomputable def c28t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c20f0803303c400d0000c0000c40cd
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c28t⟩
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  decide +kernel
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 16467559207
noncomputable def c29tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f1cfc70f13cc40f133c4031c0c730000003003c00c31
noncomputable def c29tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf34fcdc334ccd0f3730d3c34c0d003700d0c340cd
noncomputable def c29tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c29tll c29tlr
noncomputable def c29trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cc3330f3b3ce00ccfc203383c2c308cc2cf0b0ce
noncomputable def c29trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffccfc0ffc3fc03fc0fc3f303cf0f3cfcc33f
noncomputable def c29tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c29trl c29trr
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c29t⟩
theorem c29tll_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tll.values = true := by
  decide +kernel
theorem c29tlr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tlr.values = true := by
  decide +kernel
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c29tll c29tlr (by decide +kernel) c29tll_closed c29tlr_closed
theorem c29trl_closed : every (GhostNGram.checkLocal c29M c29S 1) c29trl.values = true := by
  decide +kernel
theorem c29trr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29trr.values = true := by
  decide +kernel
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c29trl c29trr (by decide +kernel) c29trl_closed c29trr_closed
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 16499559207
noncomputable def c30tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f133c4f310cc733103c4031c0c73c000003c03f00c31
noncomputable def c30tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cdcf370cd3c340cd3334c0d0c3400dcfc4ff1c03730d
noncomputable def c30tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c30tll c30tlr
noncomputable def c30trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30330ccf3fec3f83fe00cf3c23f08cc2030b0c20f080fe
noncomputable def c30trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffccfc0ffc3fc03fc0fc3f303cf0f3cfcc33f
noncomputable def c30tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c30trl c30trr
noncomputable def c30t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c30tl c30tr
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c30t⟩
theorem c30tll_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tll.values = true := by
  decide +kernel
theorem c30tlr_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tlr.values = true := by
  decide +kernel
theorem c30tl_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c30tll c30tlr (by decide +kernel) c30tll_closed c30tlr_closed
theorem c30trl_closed : every (GhostNGram.checkLocal c30M c30S 1) c30trl.values = true := by
  decide +kernel
theorem c30trr_closed : every (GhostNGram.checkLocal c30M c30S 1) c30trr.values = true := by
  decide +kernel
theorem c30tr_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c30trl c30trr (by decide +kernel) c30trl_closed c30trr_closed
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c30tl c30tr (by decide +kernel) c30tl_closed c30tr_closed
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 17728359207
noncomputable def c31tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd003700d03340f10000031c0c70f1
noncomputable def c31tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc200cc3c2030b0c2330b3c2
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c31t⟩
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tl.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tr.values = true := by
  decide +kernel
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 1091623287
noncomputable def c32tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f4c3d03c70f100f703130c700c000000c00c7c31
noncomputable def c32tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcce00ccfc2033b0ce33083c2c3f40c2c30b3c2
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c32t⟩
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tl.values = true := by
  decide +kernel
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tr.values = true := by
  decide +kernel
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 1027623387
noncomputable def c33tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc403130c430c00000c000300cc
noncomputable def c33tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc3ce00cc0c233c403d0cf40ce
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c33t⟩
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tl.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tr.values = true := by
  decide +kernel
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 387623587
noncomputable def c34tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf310ff003130c433c000030000f00fc
noncomputable def c34tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3ce030c0c23fc403d0cf40ce
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c34t⟩
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tl.values = true := by
  decide +kernel
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tr.values = true := by
  decide +kernel
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 1027623587
noncomputable def c35tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3310ff003130c433c00003c000f00fc
noncomputable def c35tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303383ce03cc33d33c4ff100f40c2
noncomputable def c35t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c35tl c35tr
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c35t⟩
theorem c35tl_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tl.values = true := by
  decide +kernel
theorem c35tr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tr.values = true := by
  decide +kernel
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c35tl c35tr (by decide +kernel) c35tl_closed c35tr_closed
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 12557223207
noncomputable def c36tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf4f3133c4c3100000c000c4331
noncomputable def c36tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c00f0c3c03303080ce0f38333
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c36t⟩
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tl.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tr.values = true := by
  decide +kernel
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 24717223207
noncomputable def c37tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d33c4ff100f4c31000030000c4f31
noncomputable def c37tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33f03fc3c303383ce030c03f
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c37t⟩
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tl.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tr.values = true := by
  decide +kernel
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 25357223207
noncomputable def c38tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3cc4cf13fc4c3100003c000c4331
noncomputable def c38tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0f303080ce0f383f3
noncomputable def c38t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c38tl c38tr
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c38t⟩
theorem c38tl_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tl.values = true := by
  decide +kernel
theorem c38tr_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tr.values = true := by
  decide +kernel
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c38tl c38tr (by decide +kernel) c38tl_closed c38tr_closed
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 19623207
noncomputable def c39t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3383ce00f433d0308f3133c4031000030030c4ff1
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c39t⟩
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  decide +kernel
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 93223207
noncomputable def c40t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30303383ce0cf4ff100f40c23cc4c310cc43c000000c000c4cf1
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c40t⟩
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  decide +kernel
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 7837223207
noncomputable def c41tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3310f0c4fc310ccc43031000000c00000c4f031
noncomputable def c41tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf4f3f13ffc40cf13fcc400f13c3c4fcf1
noncomputable def c41tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c41tll c41tlr
noncomputable def c41trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf080cfd003083f3d030f43c3d0ccf400fd
noncomputable def c41trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c030300c3c33ce0c3380cce0f3383fce
noncomputable def c41tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c41trl c41trr
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c41t⟩
theorem c41tll_closed : every (GhostNGram.checkLocal c41M c41S 2) c41tll.values = true := by
  decide +kernel
theorem c41tlr_closed : every (GhostNGram.checkLocal c41M c41S 2) c41tlr.values = true := by
  decide +kernel
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 2) c41tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c41tll c41tlr (by decide +kernel) c41tll_closed c41tlr_closed
theorem c41trl_closed : every (GhostNGram.checkLocal c41M c41S 2) c41trl.values = true := by
  decide +kernel
theorem c41trr_closed : every (GhostNGram.checkLocal c41M c41S 2) c41trr.values = true := by
  decide +kernel
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 2) c41tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c41trl c41trr (by decide +kernel) c41trl_closed c41trr_closed
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 2) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 221223207
noncomputable def c42t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30303080ce30c400000c403d
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c42t⟩
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  decide +kernel
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 1565223207
noncomputable def c43t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0338303030c03d000003130c40c2
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c43t⟩
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  decide +kernel
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 7965223207
noncomputable def c44t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0338303030c03d000003130c40c2
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c44t⟩
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  decide +kernel
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 14365223207
noncomputable def c45t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0ce0c0c0c330c403d0000c0000c40c2
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c45t⟩
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  decide +kernel
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 20765223207
noncomputable def c46tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4f3133c4ff100c4c3100000c00f00331
noncomputable def c46tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03f0cfc0ff0c0c0c303080ce0f383c3
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c46t⟩
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tl.values = true := by
  decide +kernel
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tr.values = true := by
  decide +kernel
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 413223207
noncomputable def c47t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf383030cf40c20338cf13fc4c3100000313cc403d
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c47t⟩
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  decide +kernel
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 477223207
noncomputable def c48t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf383030cf40c20338cf13fc4c3100000313cc403d
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c48t⟩
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  decide +kernel
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 541223207
noncomputable def c49t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf38303030833d00080ce3fc4f3133c4c3100000310cc403d
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c49t⟩
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  decide +kernel
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 861223207
noncomputable def c50t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccf3333ccf0cef3080ce0ccf0c2c0f40c230c400000c703100f4cc2
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c50t⟩
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  decide +kernel
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 1053223207
noncomputable def c51t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf38333030803d0cf40ce33c43313cc403100000c030c4ff1
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c51t⟩
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  decide +kernel
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 8797223207
noncomputable def c52tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc43c313f0c43031000000c00000c4f031
noncomputable def c52tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf4f3f13ffc40cf10fcc4ff313c3c4fcf1
noncomputable def c52tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c52tll c52tlr
noncomputable def c52trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf080cfd003083f3d030f43c3d0ccf400fd
noncomputable def c52trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c033300c3c33ce0c3380cce0f3383fce
noncomputable def c52tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c52trl c52trr
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c52t⟩
theorem c52tll_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tll.values = true := by
  decide +kernel
theorem c52tlr_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tlr.values = true := by
  decide +kernel
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c52tll c52tlr (by decide +kernel) c52tll_closed c52tlr_closed
theorem c52trl_closed : every (GhostNGram.checkLocal c52M c52S 2) c52trl.values = true := by
  decide +kernel
theorem c52trr_closed : every (GhostNGram.checkLocal c52M c52S 2) c52trr.values = true := by
  decide +kernel
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c52trl c52trr (by decide +kernel) c52trl_closed c52trr_closed
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 2) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 21597223207
noncomputable def c53tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf100cc430f13c3c43031000000cc0000c4f031
noncomputable def c53tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf4003d0c0f43ff13f3c433f13cfc4fff1
noncomputable def c53tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c53tll c53tlr
noncomputable def c53trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3380cc200f080cfd03cf43f3d003f400c2
noncomputable def c53trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc0f3300cfc3fce00f3833ce03f380333
noncomputable def c53tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c53trl c53trr
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c53t⟩
theorem c53tll_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tll.values = true := by
  decide +kernel
theorem c53tlr_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tlr.values = true := by
  decide +kernel
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c53tll c53tlr (by decide +kernel) c53tll_closed c53tlr_closed
theorem c53trl_closed : every (GhostNGram.checkLocal c53M c53S 2) c53trl.values = true := by
  decide +kernel
theorem c53trr_closed : every (GhostNGram.checkLocal c53M c53S 2) c53trr.values = true := by
  decide +kernel
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c53trl c53trr (by decide +kernel) c53trl_closed c53trr_closed
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 2) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 1181223207
noncomputable def c54t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf383330cf40c20338cf13fc4c3100000313cc403d
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c54t⟩
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  decide +kernel
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 20515623387
noncomputable def c55tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc403130c4f0c00000c03030ccc
noncomputable def c55tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc3fe00fc0c233c403d0cf40fe
noncomputable def c55t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c55tl c55tr
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c55t⟩
theorem c55tl_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tl.values = true := by
  decide +kernel
theorem c55tr_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tr.values = true := by
  decide +kernel
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c55tl c55tr (by decide +kernel) c55tl_closed c55tr_closed
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 7715623587
noncomputable def c56tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf313ff003130c4f3c000030030f0cfc
noncomputable def c56tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3fe033c0c23fc403d0cf40fe
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c56t⟩
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tl.values = true := by
  decide +kernel
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tr.values = true := by
  decide +kernel
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 20515623587
noncomputable def c57tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3313ff003130c4f3c00003c030f0cfc
noncomputable def c57tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff03f83fe03fc33d33c4ff100f40c2
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c57t⟩
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tl.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tr.values = true := by
  decide +kernel
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 12589223207
noncomputable def c58tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d3cc4cf100f4c3100000c000c4331
noncomputable def c58tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c30f3c3c00f03f83fe00ccc0f
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c58t⟩
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tl.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tr.values = true := by
  decide +kernel
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 24749223207
noncomputable def c59tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d33c4ff100f4c31000030000c4f31
noncomputable def c59tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffcc3f03f83fe0f0cf3f
noncomputable def c59t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c59tl c59tr
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c59t⟩
theorem c59tl_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tl.values = true := by
  decide +kernel
theorem c59tr_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tr.values = true := by
  decide +kernel
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c59tl c59tr (by decide +kernel) c59tl_closed c59tr_closed
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 25389223207
noncomputable def c60tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf4cf13fc403d30c433100003c000c4f31
noncomputable def c60tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffcc3f03f83fe0fccf3f
noncomputable def c60t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c60tl c60tr
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c60t⟩
theorem c60tl_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tl.values = true := by
  decide +kernel
theorem c60tr_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tr.values = true := by
  decide +kernel
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c60tl c60tr (by decide +kernel) c60tl_closed c60tr_closed
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 51623207
noncomputable def c61t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe0ff833d3fc403d03083313cc403100003c030c4cf1
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c61t⟩
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  decide +kernel
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 125223227
noncomputable def c62t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c300f40c203f8031000000c0330c31
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c62t⟩
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  decide +kernel
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 125223247
noncomputable def c63t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0c203f8c3100000cc00c403d
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c63t⟩
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  decide +kernel
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 125223267
noncomputable def c64t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c3c3030803e03f8c3100f40cc000000c00c4002
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c64t⟩
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  decide +kernel
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 125223327
noncomputable def c65t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c303f83fe0cf4ff100f40c23cc403130c40cc00003000f30cf1
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c65t⟩
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  decide +kernel
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 125223347
noncomputable def c66t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c303f83fe0cf4ff100f40c23cc4c310cc43cc00000cc00c4cf1
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c66t⟩
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  decide +kernel
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 125223387
noncomputable def c67tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3100c4c310cc40cc00000c00f003cc
noncomputable def c67tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3fe0c0c0c23fc403d0cf40fe
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c67t⟩
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tl.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tr.values = true := by
  decide +kernel
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 125223527
noncomputable def c68t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c0fe0ff833d3fc403d0308f3130c43310ff00000f000fc00c4cf1
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c68t⟩
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  decide +kernel
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 7869223207
noncomputable def c69tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf4303d3cfc43f313fcc4fff10f0c4f031030c40031000000f000c0c4fc31
noncomputable def c69tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf03f3c3ffe033f83cfe00f0c00c2003f800fd0f0f43f3d033f430fe
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3133) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c69t⟩
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tl.values = true := by
  decide +kernel
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tr.values = true := by
  decide +kernel
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 2) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3133) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 7997223207
noncomputable def c70t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0f0c0cf03f833d03083fe3fc4f3133c4031000030030c403d
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c70t⟩
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  decide +kernel
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 20797223207
noncomputable def c71t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3c303fc0fe0cf40c20ff8ff13cc4cf130c40000f000310cc403d
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c71t⟩
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  decide +kernel
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 445223207
noncomputable def c72t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe0f0c0c200f433d03f8f3133c4031000030030c4ff1
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c72t⟩
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  decide +kernel
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 509223207
noncomputable def c73t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe0f0c0c200f433d03f8f3133c4c3100000310cc4ff1
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c73t⟩
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  decide +kernel
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 765223227
noncomputable def c74tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dc0c4c3100f7ccc000300c3330031
noncomputable def c74tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcc0fec308cc2f30b0fe
noncomputable def c74t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c74tl c74tr
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c74t⟩
theorem c74tl_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tl.values = true := by
  decide +kernel
theorem c74tr_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tr.values = true := by
  decide +kernel
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c74tl c74tr (by decide +kernel) c74tl_closed c74tr_closed
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 765223247
noncomputable def c75tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc230c403dc0f40310000cccf333031
noncomputable def c75tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf0fe330bcc203f83f3
noncomputable def c75t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c75tl c75tr
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c75t⟩
theorem c75tl_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tl.values = true := by
  decide +kernel
theorem c75tr_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tr.values = true := by
  decide +kernel
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c75tl c75tr (by decide +kernel) c75tl_closed c75tr_closed
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 765223267
noncomputable def c76tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30020308c3100f703df3300310003c0c3333031
noncomputable def c76tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfcf30fcf3f303fb0fe330bcc2c0f8cf3
noncomputable def c76t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c76tl c76tr
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c76t⟩
theorem c76tl_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tl.values = true := by
  decide +kernel
theorem c76tr_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tr.values = true := by
  decide +kernel
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c76tl c76tr (by decide +kernel) c76tl_closed c76tr_closed
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 765223327
noncomputable def c77t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f303f83fe0cf4ff100f40c23cc403130c4ccc000030c3f30cf1
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c77t⟩
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  decide +kernel
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 765223527
noncomputable def c78tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc403130c43fc00003c033f0ffc
noncomputable def c78tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0fe0ff833d33c4ff100f40c2
noncomputable def c78t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c78tl c78tr
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c78t⟩
theorem c78tl_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tl.values = true := by
  decide +kernel
theorem c78tr_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tr.values = true := by
  decide +kernel
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c78tl c78tr (by decide +kernel) c78tl_closed c78tr_closed
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 8573223207
noncomputable def c79t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cffe0fcccfe03080fe0ff803d33c4ff130c40000c000313cc433d
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c79t⟩
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  decide +kernel
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 21373223207
noncomputable def c80tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc4f3133c4c3100003c000c4331
noncomputable def c80tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcffe0fcccfe0cf40c203f83fe
noncomputable def c80t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c80tl c80tr
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c80t⟩
theorem c80tl_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tl.values = true := by
  decide +kernel
theorem c80tr_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tr.values = true := by
  decide +kernel
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c80tl c80tr (by decide +kernel) c80tl_closed c80tr_closed
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 1085223207
noncomputable def c81t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff83f3030803d0cf40fe33c43313cc403100003c030c4ff1
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c81t⟩
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  decide +kernel
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 67639527
noncomputable def c82tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf003cc0f033c03030c00003000cc00cc0
noncomputable def c82tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330c0ce300cf0300f433d30c43313cc40c2
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c82t⟩
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tl.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tr.values = true := by
  decide +kernel
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 21837239207
noncomputable def c83t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30fc0ce03083c2300c0f100f4031000300030c40fd
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c83t⟩
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  decide +kernel
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 83639207
noncomputable def c84tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c4ccc0000c4303100c00c30000000c00033000c0c0
noncomputable def c84tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33030333830030f00c00c20ccc4003d030f400ce
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c84t⟩
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tl.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tr.values = true := by
  decide +kernel
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 2) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 86839227
noncomputable def c85tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x331ccc7031cc3003130c40c0c3003000003000cc0300c
noncomputable def c85tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0ccc3033b0ce300c0c2c30833d00f703dccf4cc2
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c85t⟩
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tl.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tr.values = true := by
  decide +kernel
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 86839247
noncomputable def c86tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x34f02dd2ee793c0b74bb99e1c00026b40000b74b99c3a6000b6840698002db19e20000162793c000286c00000008a04d36000010000000000401d34000010034f0000a1b00030002995
noncomputable def c86tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1a6016f14e7c9805bc53c3a6000100c069ee97e629f27ba5f988069800060b000c016e938d3c000b742e4f0002dd08000004530234f82dd277793e0b749dd0001ba5cc0a787005ba4e
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 817318365) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xb62dd00010000), (unpackWindows 10 3 5 0x393e1a7ce4f069e27c9e1d301a73c380030000), c86t⟩
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tl.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tr.values = true := by
  decide +kernel
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 2) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 817318365) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 86839267
noncomputable def c87tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x331c00c43031cc0c4c30c00000c000300300031
noncomputable def c87tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000200cf7033d30cf4003d30cc43331cccc7003d
noncomputable def c87tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197425) c87tll c87tlr
noncomputable def c87trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300ce0f30b3cc20033b0cc2c0308c0c203308ccc2
noncomputable def c87trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf30f30c30f30c30030333b0cce3333830c3
noncomputable def c87tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c87trl c87trr
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x330ccc00), c87t⟩
theorem c87tll_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tll.values = true := by
  decide +kernel
theorem c87tlr_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tlr.values = true := by
  decide +kernel
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197425) c87tll c87tlr (by decide +kernel) c87tll_closed c87tlr_closed
theorem c87trl_closed : every (GhostNGram.checkLocal c87M c87S 2) c87trl.values = true := by
  decide +kernel
theorem c87trr_closed : every (GhostNGram.checkLocal c87M c87S 2) c87trr.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c87trl c87trr (by decide +kernel) c87trl_closed c87trr_closed
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 2) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 86839287
noncomputable def c88tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333130c433100c430ccc3303100300c0c3003000003000cc0300c
noncomputable def c88tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc33c0c0c3300f0ce000c30333080c2c30833d00f703dccf40ce
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c88t⟩
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tl.values = true := by
  decide +kernel
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tr.values = true := by
  decide +kernel
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 86839327
noncomputable def c89tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31c03330c00c7300000300030030c0
noncomputable def c89tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330cc033c0c0c23cc403d0cf40ce
noncomputable def c89t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c89tl c89tr
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c89t⟩
theorem c89tl_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tl.values = true := by
  decide +kernel
theorem c89tr_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tr.values = true := by
  decide +kernel
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c89tl c89tr (by decide +kernel) c89tl_closed c89tr_closed
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 86839347
noncomputable def c90tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c730c00c70c00003000cc0300c
noncomputable def c90tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330cc033c0c0c23cc403d0cf40ce
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c90t⟩
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tl.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tr.values = true := by
  decide +kernel
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 86839367
noncomputable def c91tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc4f31c0c4c310cc700ccc333000003000c300031
noncomputable def c91tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0ccc3033b0ce300c0c2c30b33dc0f433d3008cc2
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c91t⟩
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tl.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tr.values = true := by
  decide +kernel
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 86839387
noncomputable def c92tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c730c00c70c00003000cc0300c
noncomputable def c92tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330cc033c0c0c23cc403d0cf40ce
noncomputable def c92t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c92tl c92tr
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c92t⟩
theorem c92tl_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tl.values = true := by
  decide +kernel
theorem c92tr_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tr.values = true := by
  decide +kernel
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c92tl c92tr (by decide +kernel) c92tl_closed c92tr_closed
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 86839427
noncomputable def c93tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc310cc4031c0f333cc0c4f00c300c000003000cc00cc0
noncomputable def c93tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf03330f0ce33080ce300f33d030b03d3cc403d0cf70c2
noncomputable def c93t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c93tl c93tr
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c93t⟩
theorem c93tl_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tl.values = true := by
  decide +kernel
theorem c93tr_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tr.values = true := by
  decide +kernel
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c93tl c93tr (by decide +kernel) c93tl_closed c93tr_closed
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 86839447
noncomputable def c94tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8e1e0001224d1c5eec7ec00000008a04d1c012c7ec00000000400d15000010034700009fb0d1c26ec7ec
noncomputable def c94tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc2dca356387a6f7bb18e1f7bdeec63878009bb100002dcaa640003372a9901a2000b6a63878137bb1
noncomputable def c94tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805316757) c94tll c94tlr
noncomputable def c94tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1a3766f12c068805bc4b01a2966f12c0035d9b946000c016e518003259b94601a2000142cd1c26f763e347000258f8d1c013763e00000114c08068812cde101a29bb3784068deecde10001b954c08d1c5ef763e
noncomputable def c94t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 859252949) c94tl c94tr
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2ecda59b00b77bdd37b813766e42dcaf7626ec025800240010000), (unpackWindows 4 3 5 0x347003440030000), c94t⟩
theorem c94tll_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tll.values = true := by
  decide +kernel
theorem c94tlr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tlr.values = true := by
  decide +kernel
theorem c94tl_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805316757) c94tll c94tlr (by decide +kernel) c94tll_closed c94tlr_closed
theorem c94tr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tr.values = true := by
  decide +kernel
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 2) c94t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 859252949) c94tl c94tr (by decide +kernel) c94tl_closed c94tr_closed
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 86839467
noncomputable def c95tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc33d300f4033dcccc403310ccc4003d0c0c40031300c4c03c00000c00030cf33031
noncomputable def c95tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cc3cc30c3cc3cc00cccce0c00c30c33033b3cc20033b30c20030830c2033080cce
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c95t⟩
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tl.values = true := by
  decide +kernel
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tr.values = true := by
  decide +kernel
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 2) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 86839487
noncomputable def c96tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc4f31c0c4c310cc703cccf33000003000c300031
noncomputable def c96tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf03330c0cec338c03030b0c2c0f433dccf4cc2
noncomputable def c96t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c96tl c96tr
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c96t⟩
theorem c96tl_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tl.values = true := by
  decide +kernel
theorem c96tr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tr.values = true := by
  decide +kernel
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c96tl c96tr (by decide +kernel) c96tl_closed c96tr_closed
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 86839527
noncomputable def c97tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31c0f333c00c70c00003000cc00cc0
noncomputable def c97tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330cc033c0c0c23cc403d0cf40ce
noncomputable def c97t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c97tl c97tr
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c97t⟩
theorem c97tl_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tl.values = true := by
  decide +kernel
theorem c97tr_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tr.values = true := by
  decide +kernel
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c97tl c97tr (by decide +kernel) c97tl_closed c97tr_closed
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 86839547
noncomputable def c98tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c4331c3f33fc00c73c0c0f33000003000c30333c
noncomputable def c98tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0c3ce300cf030cf40c233c4ff100f40ce
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c98t⟩
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tl.values = true := by
  decide +kernel
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tr.values = true := by
  decide +kernel
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 86839567
noncomputable def c99tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc4f31c0c4c310cc703cccf33000003000c300031
noncomputable def c99tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf03330c0cec338c03030b0c2c0f433dccf4cc2
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c99t⟩
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tl.values = true := by
  decide +kernel
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tr.values = true := by
  decide +kernel
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 86839587
noncomputable def c100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c733c00c70c00003000cc0303c
noncomputable def c100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330cc033c0c0c23cc403d0cf40ce
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c100t⟩
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tl.values = true := by
  decide +kernel
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tr.values = true := by
  decide +kernel
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 1370039207
noncomputable def c101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03303c3c20c080c203380f100f4031000300030c40fd
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c101t⟩
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  decide +kernel
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 2650039207
noncomputable def c102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f430200f703d03f4c3103c40310003000c0c70f1
noncomputable def c102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03303cfc2033b0ce33083c23c080c2c30b3c2
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c102t⟩
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tl.values = true := by
  decide +kernel
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tr.values = true := by
  decide +kernel
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 3930039207
noncomputable def c103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f700200f703d03f4c3103c40310003000c0c70f1
noncomputable def c103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cc0f3f080cec338cc20f080c2cc08f02c30b3c2
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c103t⟩
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tl.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tr.values = true := by
  decide +kernel
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 5210039207
noncomputable def c104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f430200f703d03f4c3103c40310003000c0c70f1
noncomputable def c104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cc0f033b0cec00c3c2cf0b0c23c080c23308fc2
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c104t⟩
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tl.values = true := by
  decide +kernel
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tr.values = true := by
  decide +kernel
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 9050039207
noncomputable def c105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03303c3c20c080c203380f100f4031000300030c40fd
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c105t⟩
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  decide +kernel
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 10330039207
noncomputable def c106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f0338c030f08302030800e03f40f100f4031000300030c4002
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c106t⟩
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  decide +kernel
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 11610039207
noncomputable def c107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f300c00f03380c20f0800303f40f100f4031000300030c4302
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c107t⟩
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  decide +kernel
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 16730039207
noncomputable def c108tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f7c0fdf03c4003df00f43031cc0c4003100000c000f00c400f1
noncomputable def c108tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0ff303ff03383003cc00c03c23cf0800c200c08f3023c30800ce
noncomputable def c108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c108tl c108tr
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xfcc3f00), c108t⟩
theorem c108tl_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tl.values = true := by
  decide +kernel
theorem c108tr_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tr.values = true := by
  decide +kernel
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 2) c108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c108tl c108tr (by decide +kernel) c108tl_closed c108tr_closed
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 21850039207
noncomputable def c109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0330fc3c20c080c203380f100f4031000300030c40fd
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c109t⟩
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  decide +kernel
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 23130039207
noncomputable def c110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0330fc3c20c080c203380f100f4031000300030c40fd
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c110t⟩
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  decide +kernel
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 93239227
noncomputable def c111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc4f3130c4031c0c4331c0300c0c3003000003000cc0330c
noncomputable def c111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf03330c303c338c03cc0f0c2330b33dc0f433d03080ce
noncomputable def c111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c111tl c111tr
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c111t⟩
theorem c111tl_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tl.values = true := by
  decide +kernel
theorem c111tr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tr.values = true := by
  decide +kernel
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c111tl c111tr (by decide +kernel) c111tl_closed c111tr_closed
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 93239247
noncomputable def c112tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8a04d36000286ce4d8000a1b000b005bc5000000000401d34000010034d800004026cb005bc50
noncomputable def c112tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc2de27b4d360b78dd9e4d82de37640698002db1000c000a6558e98002da19b1c00026b40000b78dd9
noncomputable def c112tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2665027208585) c112tll c112tlr
noncomputable def c112tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9f26016d98f9360b74b3b01a6016d98c0000b74b1b63a6000100c069800060b34d82dd2cec003005ba4e34d8002dd0b936000b74201a7bc6f8cb93e0b789ed00000114c080006f1b3029f27bc6f8ca6c7005ba4e
noncomputable def c112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 910008224237) c112tl c112tr
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xb62de00010000), (unpackWindows 10 3 5 0x393e1a7c9f26c74c069cd8ee4d869b00030000), c112t⟩
theorem c112tll_closed : every (GhostNGram.checkLocal c112M c112S 2) c112tll.values = true := by
  decide +kernel
theorem c112tlr_closed : every (GhostNGram.checkLocal c112M c112S 2) c112tlr.values = true := by
  decide +kernel
theorem c112tl_closed : every (GhostNGram.checkLocal c112M c112S 2) c112tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2665027208585) c112tll c112tlr (by decide +kernel) c112tll_closed c112tlr_closed
theorem c112tr_closed : every (GhostNGram.checkLocal c112M c112S 2) c112tr.values = true := by
  decide +kernel
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 2) c112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 910008224237) c112tl c112tr (by decide +kernel) c112tl_closed c112tr_closed
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 93239267
noncomputable def c113tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc7003133300c00c30c30c0c00330000c000000c000c03030cc0
noncomputable def c113tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3033d30cf4003dc00f4033d30cc43331cc0c40331c0cc73331
noncomputable def c113tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c113tll c113tlr
noncomputable def c113trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303380ccecf30800cec033b0cc233308c0c20030b00c2033083cc2
noncomputable def c113trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cc3cf30f33030c30f30c3c0c0cc30333338300300c0c3303
noncomputable def c113tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199886) c113trl c113trr
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x330ccc00), c113t⟩
theorem c113tll_closed : every (GhostNGram.checkLocal c113M c113S 2) c113tll.values = true := by
  decide +kernel
theorem c113tlr_closed : every (GhostNGram.checkLocal c113M c113S 2) c113tlr.values = true := by
  decide +kernel
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 2) c113tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c113tll c113tlr (by decide +kernel) c113tll_closed c113tlr_closed
theorem c113trl_closed : every (GhostNGram.checkLocal c113M c113S 2) c113trl.values = true := by
  decide +kernel
theorem c113trr_closed : every (GhostNGram.checkLocal c113M c113S 2) c113trr.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 2) c113tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199886) c113trl c113trr (by decide +kernel) c113trl_closed c113trr_closed
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 2) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 93239287
noncomputable def c114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc4331ccc7031cc3003130c700cc30000ccc00000c000300030030c
noncomputable def c114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc33c0c0c30c0c003300f303033b0c2330b33dc0f433d030b0ce
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c114t⟩
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tl.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tr.values = true := by
  decide +kernel
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 93239327
noncomputable def c115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c700ccc30031cc000c0000300030030c0
noncomputable def c115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3300c3033c0c0c23cc403d0cf40ce
noncomputable def c115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c115tl c115tr
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c115t⟩
theorem c115tl_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tl.values = true := by
  decide +kernel
theorem c115tr_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tr.values = true := by
  decide +kernel
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c115tl c115tr (by decide +kernel) c115tl_closed c115tr_closed
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 93239347
noncomputable def c116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31c03330c00c40c00003000cc030c0
noncomputable def c116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3300c3033c0c0c23cc403d0cf40ce
noncomputable def c116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c116tl c116tr
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c116t⟩
theorem c116tl_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tl.values = true := by
  decide +kernel
theorem c116tr_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tr.values = true := by
  decide +kernel
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c116tl c116tr (by decide +kernel) c116tl_closed c116tr_closed
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 93239367
noncomputable def c117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc403d0cc703130c7331cc330c0c03330000030000300031
noncomputable def c117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf03330c303c338c03cc0f0c23308c020cf733d03080ce
noncomputable def c117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c117tl c117tr
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c117t⟩
theorem c117tl_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tl.values = true := by
  decide +kernel
theorem c117tr_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tr.values = true := by
  decide +kernel
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c117tl c117tr (by decide +kernel) c117tl_closed c117tr_closed
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 93239387
noncomputable def c118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31c03330c00c40c00003000cc030c0
noncomputable def c118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3300c3033c0c0c23cc403d0cf40ce
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c118t⟩
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tl.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tr.values = true := by
  decide +kernel
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 93239427
noncomputable def c119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333130c433100c703cccf3031c300f000300c000003000cc00cc0
noncomputable def c119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0ccc30c0f0ce300f30333080c2c30833d00f703dccf40ce
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c119t⟩
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tl.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tr.values = true := by
  decide +kernel
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 93239447
noncomputable def c120tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd1501367e400280166d2000a26d9b4834540009f90d1d0129b3000000000400d15000010034740026cc0d1d2529b30
noncomputable def c120tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8a9e04a53640005b36cd18a9e00253640688002ca900000008a062a78000489000c000a2540000b36cd1
noncomputable def c120tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 899029362660) c120tll c120tlr
noncomputable def c120trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd15252963e00019b64c08d15000963e345404a58f8068a536ce9000c2cda3940035b368e501a204db3a40000045302
noncomputable def c120trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1a29b6556c068a52cd2b01a2016556c0005b32a1b000c9b66518068800050b00002cca86c068812cd2b
noncomputable def c120tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805673286) c120trl c120trr
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2381464114393) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x9b6402cdb36166c94d809b2529025200240010000), (unpackWindows 4 3 5 0x1a268a80030000), c120t⟩
theorem c120tll_closed : every (GhostNGram.checkLocal c120M c120S 2) c120tll.values = true := by
  decide +kernel
theorem c120tlr_closed : every (GhostNGram.checkLocal c120M c120S 2) c120tlr.values = true := by
  decide +kernel
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 2) c120tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 899029362660) c120tll c120tlr (by decide +kernel) c120tll_closed c120tlr_closed
theorem c120trl_closed : every (GhostNGram.checkLocal c120M c120S 2) c120trl.values = true := by
  decide +kernel
theorem c120trr_closed : every (GhostNGram.checkLocal c120M c120S 2) c120trr.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 2) c120tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805673286) c120trl c120trr (by decide +kernel) c120trl_closed c120trr_closed
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 2) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2381464114393) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 93239467
noncomputable def c121tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3133300c03c30cf0c0c000000c000003000cc0
noncomputable def c121tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33d000f4c03d00cf433310c0c7303100cc73331
noncomputable def c121tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c121tll c121tlr
noncomputable def c121trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccce00338c0ce033380cc20030830c2cc30b3cc2
noncomputable def c121trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf30f30c30f30f3303cc00c03030cc0c30c3
noncomputable def c121tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12291) c121trl c121trr
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c121t⟩
theorem c121tll_closed : every (GhostNGram.checkLocal c121M c121S 2) c121tll.values = true := by
  decide +kernel
theorem c121tlr_closed : every (GhostNGram.checkLocal c121M c121S 2) c121tlr.values = true := by
  decide +kernel
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 2) c121tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c121tll c121tlr (by decide +kernel) c121tll_closed c121tlr_closed
theorem c121trl_closed : every (GhostNGram.checkLocal c121M c121S 2) c121trl.values = true := by
  decide +kernel
theorem c121trr_closed : every (GhostNGram.checkLocal c121M c121S 2) c121trr.values = true := by
  decide +kernel
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 2) c121tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12291) c121trl c121trr (by decide +kernel) c121trl_closed c121trr_closed
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 2) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 93239487
noncomputable def c122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33313cc4c3100c70310cc70c0c0f33000003000030333c
noncomputable def c122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf03330c303c338c03cc0f0c2330b33dc0f433d03080ce
noncomputable def c122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c122tl c122tr
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c122t⟩
theorem c122tl_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tl.values = true := by
  decide +kernel
theorem c122tr_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tr.values = true := by
  decide +kernel
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c122tl c122tr (by decide +kernel) c122tl_closed c122tr_closed
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 93239527
noncomputable def c123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c703cccf003103030c00003000cc00cc0
noncomputable def c123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3300c3033c0c0c23cc403d0cf40ce
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c123t⟩
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tl.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tr.values = true := by
  decide +kernel
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 93239547
noncomputable def c124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3130c70fcc0f333ccff30c00f03300000300003033c0
noncomputable def c124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc33f0c3030f38c033c0c33d0308ff13cc4cf100f40ce
noncomputable def c124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c124tl c124tr
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c124t⟩
theorem c124tl_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tl.values = true := by
  decide +kernel
theorem c124tr_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tr.values = true := by
  decide +kernel
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c124tl c124tr (by decide +kernel) c124tl_closed c124tr_closed
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 93239567
noncomputable def c125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33313cc4c3100c70310cc70c0c0f33000003000030333c
noncomputable def c125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf03330c303c338c03cc0f0c2330b33dc0f433d03080ce
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c125t⟩
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tl.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tr.values = true := by
  decide +kernel
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 93239587
noncomputable def c126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31c0f333c00c40c00003000cc030c0
noncomputable def c126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3300c3033c0c0c23cc403d0cf40ce
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c126t⟩
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tl.values = true := by
  decide +kernel
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tr.values = true := by
  decide +kernel
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 99639527
noncomputable def c127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3c03f0c3c3f0303cccf0cc00f033000003000c3033c0
noncomputable def c127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc33f0cc0303080fe3c0cf3100f4c31cff00310cc433d
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c127t⟩
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tl.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tr.values = true := by
  decide +kernel
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part069

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part069
noncomputable def c128M : Machine 4 := unpackMachine4 115639227
noncomputable def c128tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc0c3003c0cf0330000030000c000c0
noncomputable def c128tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc43cccf300ccc03030ccc330cc
noncomputable def c128tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12) c128tll c128tlr
noncomputable def c128trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf703d0cf4f3130c4331ccc403d
noncomputable def c128trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0cf03330f0fec308cc203f8c03
noncomputable def c128tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c128trl c128trr
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c128t⟩
theorem c128tll_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tll.values = true := by
  decide +kernel
theorem c128tlr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tlr.values = true := by
  decide +kernel
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12) c128tll c128tlr (by decide +kernel) c128tll_closed c128tlr_closed
theorem c128trl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128trl.values = true := by
  decide +kernel
theorem c128trr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128trr.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c128trl c128trr (by decide +kernel) c128trl_closed c128trr_closed
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 115639247
noncomputable def c129tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc733c030330ccccc0f00c3c000000c00000f0033c0
noncomputable def c129tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003d0fcc73f31000f70f310c0c7303103cc4cf31
noncomputable def c129tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c129tll c129tlr
noncomputable def c129trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc20330b0cc23330b00c2c3cf4cf3d00308c0c2
noncomputable def c129trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333c3333f830030cf0c0cfe003fb00fe303fb0cfe
noncomputable def c129tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212162) c129trl c129trr
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 5 3 2 0x330ccc00), c129t⟩
theorem c129tll_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tll.values = true := by
  decide +kernel
theorem c129tlr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tlr.values = true := by
  decide +kernel
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c129tll c129tlr (by decide +kernel) c129tll_closed c129tlr_closed
theorem c129trl_closed : every (GhostNGram.checkLocal c129M c129S 2) c129trl.values = true := by
  decide +kernel
theorem c129trr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129trr.values = true := by
  decide +kernel
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212162) c129trl c129trr (by decide +kernel) c129trl_closed c129trr_closed
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 2) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 115639267
noncomputable def c130tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc0009a540035e326953350f53d5400000002281000178c8a04cd40057a443350f55e9100000af191800000000400cd400001000000abc6460cd4004f550
noncomputable def c130tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x19a2bc512c066aaf144b6a2827a9f79a8a29ea7de019a000102c00300578b6000cf55e2d80000045302019a27aae84066a9eaba100011914c09a8a00027de
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27514645409) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xf55c02bde3255e22bc5ea7804f53d427a80010000), (unpackWindows 4 3 5 0x19a66a00030000), c130t⟩
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tl.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tr.values = true := by
  decide +kernel
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 2) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27514645409) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 115639327
noncomputable def c131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3333cccf0300ccc30f00c300c000003000cc003c0
noncomputable def c131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0c0fe300cf0300f433d30c43313cc40c2
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c131t⟩
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tl.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tr.values = true := by
  decide +kernel
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 115639347
noncomputable def c132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cc00c700ccc330ccc3003c00003000cc033c0
noncomputable def c132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0cc033c0ccc30cf40c20cc4f3100f40fe
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c132t⟩
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tl.values = true := by
  decide +kernel
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tr.values = true := by
  decide +kernel
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 115639387
noncomputable def c133tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cc00c700ccc330ccc3003c00003000cc033c0
noncomputable def c133tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0cc033c0ccc30cf40c20cc4f3100f40fe
noncomputable def c133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c133tl c133tr
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c133t⟩
theorem c133tl_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tl.values = true := by
  decide +kernel
theorem c133tr_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tr.values = true := by
  decide +kernel
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c133tl c133tr (by decide +kernel) c133tl_closed c133tr_closed
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 115639427
noncomputable def c134tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f03fc00f00cc0f3033c0fc033003c00c000003000f0030c0
noncomputable def c134tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc70313ff03fccff3ffc33f3f3cc3f333c30f3c3c3cf3cfc
noncomputable def c134tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12348) c134tll c134tlr
noncomputable def c134trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf40c2ccf7c3d0cf4f3dc0f7f3100f7331f0c43313cc4c3d
noncomputable def c134trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0ffc3330cf03fc0fcc3300ccfef3f80fe330bcc2c3fbc03
noncomputable def c134tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c134trl c134trr
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c134t⟩
theorem c134tll_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tll.values = true := by
  decide +kernel
theorem c134tlr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tlr.values = true := by
  decide +kernel
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12348) c134tll c134tlr (by decide +kernel) c134tll_closed c134tlr_closed
theorem c134trl_closed : every (GhostNGram.checkLocal c134M c134S 1) c134trl.values = true := by
  decide +kernel
theorem c134trr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134trr.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c134trl c134trr (by decide +kernel) c134trl_closed c134trr_closed
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 115639467
noncomputable def c135t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c3003f83003033080f3d0030b303e03cc400310c0c403c000000c000303f0003d
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c135t⟩
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 2) c135t.values = true := by
  decide +kernel
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 115639527
noncomputable def c136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f33fc3f0303cccf0cc00f033000003000c3033c0
noncomputable def c136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0c0fe300cf0300f433d30c43313cc40c2
noncomputable def c136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c136tl c136tr
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c136t⟩
theorem c136tl_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tl.values = true := by
  decide +kernel
theorem c136tr_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tr.values = true := by
  decide +kernel
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c136tl c136tr (by decide +kernel) c136tl_closed c136tr_closed
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 115639547
noncomputable def c137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc4c31ccf30fccff03c0cf033000003000c30303c
noncomputable def c137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cfc30ff8c033c0c33d0308ff13cc4cf100f40fe
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c137t⟩
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tl.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tr.values = true := by
  decide +kernel
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 115639587
noncomputable def c138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fc00c703cccf30fcc3003c00003000cc033c0
noncomputable def c138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0cc033c0ccc30cf40c20cc4f3100f40fe
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c138t⟩
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tl.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tr.values = true := by
  decide +kernel
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 2678839207
noncomputable def c139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff73fd03f403dc0f70fdcfc4c310fc40310003000c0c4ff1
noncomputable def c139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc030ffb3fe303cfc203f83c2c308cc2cf0b0fe
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c139t⟩
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tl.values = true := by
  decide +kernel
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tr.values = true := by
  decide +kernel
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 3958839207
noncomputable def c140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdc3f43fdc0f4ff100f40fd0fc4c3133c40310003000c0c73f1
noncomputable def c140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf303cccfcffb0fe0ff8c03c0fb3c23f08cc2030b0c20f080fe
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c140t⟩
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tl.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tr.values = true := by
  decide +kernel
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 5238839207
noncomputable def c141tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d0fc73f13fc7031000300000c4c31
noncomputable def c141tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0b0c2330b3fd03f70fd0ff40c2
noncomputable def c141tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c141tll c141tlr
noncomputable def c141trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00c3fe3f080fec3fb3fe
noncomputable def c141trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3f0cfc03cc0f033cccf
noncomputable def c141tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c141trl c141trr
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c141t⟩
theorem c141tll_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tll.values = true := by
  decide +kernel
theorem c141tlr_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tlr.values = true := by
  decide +kernel
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c141tll c141tlr (by decide +kernel) c141tll_closed c141tlr_closed
theorem c141trl_closed : every (GhostNGram.checkLocal c141M c141S 1) c141trl.values = true := by
  decide +kernel
theorem c141trr_closed : every (GhostNGram.checkLocal c141M c141S 1) c141trr.values = true := by
  decide +kernel
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c141trl c141trr (by decide +kernel) c141trl_closed c141trr_closed
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 10358839207
noncomputable def c142tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c4ccc0000c4c30000000c00033000c0c0
noncomputable def c142tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f40c3d003f403f10ccc400f1033c4003d
noncomputable def c142tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c142tll c142tlr
noncomputable def c142tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf33c330f0c33c300f0f00c33030f03c0cfe00cf800fe000f800c200f080fc2030f83003
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 2 3 2 0xc0), c142t⟩
theorem c142tll_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tll.values = true := by
  decide +kernel
theorem c142tlr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tlr.values = true := by
  decide +kernel
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c142tll c142tlr (by decide +kernel) c142tll_closed c142tlr_closed
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tr.values = true := by
  decide +kernel
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 2) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 11638839207
noncomputable def c143tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333100fc40c31000c430310f0c4c30030300cc0000000c00000c00ccc0
noncomputable def c143tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cf0f33c33030300c3c0300c3c00fe033f800c2030f403fd03f083003
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 2 3 2 0xc0), c143t⟩
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tl.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tr.values = true := by
  decide +kernel
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 2) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 15478839207
noncomputable def c144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff7cfdf0f40fd0ff7c310fc4031000300030c403d
noncomputable def c144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fcc03f00ccfe0f080fef3f8c3f
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c144t⟩
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tl.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tr.values = true := by
  decide +kernel
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 16758839207
noncomputable def c145tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff100f43f1cfc4ff1c0c4c31000300000c7c31
noncomputable def c145tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x308ffdfff7c02f3f43fd03f70fd33f73fd
noncomputable def c145tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c145tll c145tlr
noncomputable def c145trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef3fbc3e03fb0fecf08fc2330bcc20f0bfc2
noncomputable def c145trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff300cc3fcff8ffefffbc3f
noncomputable def c145tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c145trl c145trr
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c145t⟩
theorem c145tll_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tll.values = true := by
  decide +kernel
theorem c145tlr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tlr.values = true := by
  decide +kernel
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c145tll c145tlr (by decide +kernel) c145tll_closed c145tlr_closed
theorem c145trl_closed : every (GhostNGram.checkLocal c145M c145S 1) c145trl.values = true := by
  decide +kernel
theorem c145trr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145trr.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c145trl c145trr (by decide +kernel) c145trl_closed c145trr_closed
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 18038839207
noncomputable def c146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff40c203f43fd3ff7c310fc4031000300030c403d
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff300fc0303f8cfef3f8c3f
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c146t⟩
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tl.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 21878839207
noncomputable def c147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff30fccff03f80c20f08c0303f43f100f4031000300030c43fd
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c147t⟩
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  decide +kernel
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 23158839207
noncomputable def c148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fc3fe0f080fe300c3fd00f40fd30c4000c0000310fc40c2
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c148t⟩
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  decide +kernel
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 1402039207
noncomputable def c149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03303c0c20f080fe30c403d000300000c40fd
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c149t⟩
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  decide +kernel
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 2682039207
noncomputable def c150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd00f703d03f7031000300000c4c31
noncomputable def c150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03fb0fe300f3c2c308cc20f08fc2
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c150t⟩
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tl.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tr.values = true := by
  decide +kernel
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 3962039207
noncomputable def c151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00b03d03f70fdc0c4c31000300000c403d
noncomputable def c151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03fb0fe300f3c2c308cc20f08fc2
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c151t⟩
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tl.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tr.values = true := by
  decide +kernel
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 5242039207
noncomputable def c152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30b03d03f70fdc0c4c31000300000c403d
noncomputable def c152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc3fb003300cfc233083c2cf080fe
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c152t⟩
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tl.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tr.values = true := by
  decide +kernel
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 9082039207
noncomputable def c153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03303c0c20f080fe30c403d000300000c40fd
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c153t⟩
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  decide +kernel
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 10362039207
noncomputable def c154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cc0f0f0803e03f803d03f4031000300030c40c2
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c154t⟩
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  decide +kernel
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 11642039207
noncomputable def c155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303c0030f080fe300c03d03f4031000300030c40c2
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c155t⟩
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  decide +kernel
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 15482039207
noncomputable def c156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc20f083fd03f7cfdfff7c3100f4031000300030c7c3d
noncomputable def c156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff30ffc3ff3ffffe300c3fe33fbcfe3ffbc03
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c156t⟩
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tl.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tr.values = true := by
  decide +kernel
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 16762039207
noncomputable def c157tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f7c3100f7031000300000c4c31
noncomputable def c157tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30b0c2330bc02c3f43fdcff40c2
noncomputable def c157tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c157tll c157tlr
noncomputable def c157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33ffffecff8ffe300fcfec3f8cfef0fb3c23f0bfc203f83fe
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c157t⟩
theorem c157tll_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tll.values = true := by
  decide +kernel
theorem c157tlr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tlr.values = true := by
  decide +kernel
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c157tll c157tlr (by decide +kernel) c157tll_closed c157tlr_closed
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tr.values = true := by
  decide +kernel
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 18042039207
noncomputable def c158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f8cfe0ff40c20f0bc3100f4031000300030c40fd
noncomputable def c158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff300fc030ff8ffefff8c3f
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c158t⟩
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tl.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tr.values = true := by
  decide +kernel
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 21882039207
noncomputable def c159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0330fc0c20f080fe30c403d000300000c40fd
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c159t⟩
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  decide +kernel
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 23162039207
noncomputable def c160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0330fc0c20f080fe30c403d000300000c40fd
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c160t⟩
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  decide +kernel
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 125239227
noncomputable def c161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc030f0c03d03080fe033003100030000030c31
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c161t⟩
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  decide +kernel
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 125239247
noncomputable def c162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0c203f8c0300c4c310003000033003d
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c162t⟩
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  decide +kernel
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 125239267
noncomputable def c163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c303f80c200f8c0300f403130c400c00030000330002
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c163t⟩
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  decide +kernel
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 125239327
noncomputable def c164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc700ccc300cc0c03300000300030030c0
noncomputable def c164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3300cf03330c0c23cc403d0cf40fe
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c164t⟩
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tl.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tr.values = true := by
  decide +kernel
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 125239347
noncomputable def c165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31cc300cc00c70c00003000cc0300c
noncomputable def c165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3300cf03330c0c23cc403d0cf40fe
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c165t⟩
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tl.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tr.values = true := by
  decide +kernel
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 125239387
noncomputable def c166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c730c033003103030c00003000cc0300c
noncomputable def c166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c3033c0ccc303080fe3cc403d0cf4c03
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c166t⟩
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tl.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tr.values = true := by
  decide +kernel
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 125239527
noncomputable def c167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fc0ff333c3f0303c03f0cc00f033000003000c3033c0
noncomputable def c167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0cf0303f8c03330c03d0cf433100c4c313cc40c2
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c167t⟩
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tl.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tr.values = true := by
  decide +kernel
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 125239587
noncomputable def c168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0c203f8c0300c4c31000300003f003d
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c168t⟩
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  decide +kernel
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 403639447
noncomputable def c169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff130c4f3133c433c000030000f0031
noncomputable def c169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0cf03330c3ce0cf40c20338c03
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c169t⟩
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tl.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tr.values = true := by
  decide +kernel
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 406839447
noncomputable def c170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff10cc4f3133c4031000003c0cf0c31
noncomputable def c170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0cf03330c3ce0cf40c20338c03
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c170t⟩
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tl.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tr.values = true := by
  decide +kernel
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 413239447
noncomputable def c171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3cc4cf13fc4031000003c0cf0c31
noncomputable def c171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0cf03330cc0303080ce0f38303
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c171t⟩
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tl.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tr.values = true := by
  decide +kernel
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 435639447
noncomputable def c172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf130c43313cc433c00003c000f0031
noncomputable def c172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3300cf03330c0fe00f433d03083fe
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c172t⟩
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tl.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tr.values = true := by
  decide +kernel
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 445239447
noncomputable def c173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff130c4f3133c433c000030000f0031
noncomputable def c173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc33c0ccc30f0c3fe0cf40c203f8c03
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c173t⟩
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tl.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tr.values = true := by
  decide +kernel
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 384439527
noncomputable def c174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0ccc30cf40c2300c0310cc403c00000c00cf003d
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c174t⟩
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  decide +kernel
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 4224439547
noncomputable def c175tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f700fd303c4003dc00f70031003c7003c00000003c000c700f1
noncomputable def c175tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03f300f0cf0b33c20c00c03c2c0f0b00c23000800c230308c3c2
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c175t⟩
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tl.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tr.values = true := by
  decide +kernel
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 2) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 5504439547
noncomputable def c176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cc0f03083c2c00c0f100f403c0000c0000c40fd
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c176t⟩
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  decide +kernel
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 14464439547
noncomputable def c177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00cc3f0f080fd0308c0300f403103c403c0003c0030f0c3d
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c177t⟩
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  decide +kernel
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 18304439547
noncomputable def c178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00cc3f03083c2300c0f100f4c3c000003c00c40fd
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c178t⟩
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  decide +kernel
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 384439587
noncomputable def c179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc30308c033c0c03100f403c00003000cf033d
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c179t⟩
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  decide +kernel
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 563639207
noncomputable def c180t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0ccc300f833e300c03d0cf403100000c00cc40c2
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c180t⟩
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  decide +kernel
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 14646839207
noncomputable def c181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00cc3f30f83c200f8c0303f403d30f40310003c0003c40c2
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c181t⟩
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  decide +kernel
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 15955639207
noncomputable def c182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d33c4ff100f4c31000030000c4f31
noncomputable def c182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcfc300fcf0303383ce300ccc3
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c182t⟩
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tl.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tr.values = true := by
  decide +kernel
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 15987639207
noncomputable def c183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3cc4cf13fc4c3100003c000c4331
noncomputable def c183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f330cfc300fcc0303080fe0ff8f03
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c183t⟩
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tl.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tr.values = true := by
  decide +kernel
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 21056439207
noncomputable def c184t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f300cf03330c03d0cf403100000c00cc40c2
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c184t⟩
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  decide +kernel
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 771639527
noncomputable def c185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33df0c403df0f703c0000cc0f300031
noncomputable def c185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cfccefcf40c23338c33
noncomputable def c185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c185tl c185tr
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c185t⟩
theorem c185tl_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tl.values = true := by
  decide +kernel
theorem c185tr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tr.values = true := by
  decide +kernel
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c185tl c185tr (by decide +kernel) c185tl_closed c185tr_closed
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 21261239207
noncomputable def c186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d00f7c3d0cf40310000cc0f303c31
noncomputable def c186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccf3f3ccc330308ccef33bc33
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c186t⟩
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tl.values = true := by
  decide +kernel
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tr.values = true := by
  decide +kernel
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 787639227
noncomputable def c187tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4a05a36961eb8368da5801a00016961eb80005a587ae05a369616f5d1b683c93d746da0f16f580b683c0000000040000300b683c93d602da0f000951b683c
noncomputable def c187tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x16f5d1b47b593d746d1ed56f580b47b593d602d1ed400900b47b55bd60001e564f580007955bd20000a04cf5800028100000008a040030002795
noncomputable def c187tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 79514098264) c187tll c187tlr
noncomputable def c187trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x678005b2e7ade5a36cb8000004530200005a36469eb78005b265bd746d1b064f5d1b46c1000c02d1b056f580b46c193d602d1b0400951b46c1
noncomputable def c187trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1eb7b68d5d3049eda3574c12780055d37ade5a3574c127968d5d37ade000120c067800058b7adeda36cb8127b68db2e0000da36529eb780055d3
noncomputable def c187tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 79346326318) c187trl c187trr
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2501593013) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x146d005a368d2d1a00140010000), (unpackWindows 8 3 5 0x24093deb780cf93d6b7ac0030000), c187t⟩
theorem c187tll_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tll.values = true := by
  decide +kernel
theorem c187tlr_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tlr.values = true := by
  decide +kernel
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 79514098264) c187tll c187tlr (by decide +kernel) c187tll_closed c187tlr_closed
theorem c187trl_closed : every (GhostNGram.checkLocal c187M c187S 2) c187trl.values = true := by
  decide +kernel
theorem c187trr_closed : every (GhostNGram.checkLocal c187M c187S 2) c187trr.values = true := by
  decide +kernel
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 79346326318) c187trl c187trr (by decide +kernel) c187trl_closed c187trr_closed
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 2) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2501593013) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 787639267
noncomputable def c188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c2333bc31000030c00c403d
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c188t⟩
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  decide +kernel
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 787639287
noncomputable def c189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f7031f0c403d3c33f0c000030ccc30031
noncomputable def c189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ccc33f0cc0f3f308cce030b0c2330bcce
noncomputable def c189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c189tl c189tr
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c189t⟩
theorem c189tl_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tl.values = true := by
  decide +kernel
theorem c189tr_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tr.values = true := by
  decide +kernel
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c189tl c189tr (by decide +kernel) c189tl_closed c189tr_closed
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 787639327
noncomputable def c190tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3c4f3f13ccc4ff313c3c400313c0c4030c000000c0003c30fc31
noncomputable def c190tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33330fccc3fce0c0cc3c330c3383cce000f40c3d0030833ce
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c190t⟩
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 2) c190tl.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 2) c190tr.values = true := by
  decide +kernel
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 2) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 787639347
noncomputable def c191tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3c4f3f13ccc4ff313c3c4f031030c40f0c00000030c000c4fc31
noncomputable def c191tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33330fccc3fce0c0cc3c330c3383cce000f40c3d0030833ce
noncomputable def c191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c191tl c191tr
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c191t⟩
theorem c191tl_closed : every (GhostNGram.checkLocal c191M c191S 2) c191tl.values = true := by
  decide +kernel
theorem c191tr_closed : every (GhostNGram.checkLocal c191M c191S 2) c191tr.values = true := by
  decide +kernel
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 2) c191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c191tl c191tr (by decide +kernel) c191tl_closed c191tr_closed
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 787639367
noncomputable def c192tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x25685a0f24fad9b683cabeb66da0f2afa80b683c0000000040000300b683c93ea02da0f000959b683c
noncomputable def c192tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2402d9ed6afa8000795000c0009e540000002281abeb685a0f2af4800028133d60000a064fa8000795
noncomputable def c192tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2541238708284) c192tlll c192tllr
noncomputable def c192tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2402d9b064fada167b5abeb6859ed6afad9b67b5abea02d9ed400959b67b593eb66d9ed40095a167b5
noncomputable def c192tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x114c0a4fada166c1abeb6859b06afad9b66c1abea02d9b0400959b66c193eb66d9b040095a166c1
noncomputable def c192tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2541144991425) c192tlrl c192tlrr
noncomputable def c192tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2541144991669) c192tll c192tlr
noncomputable def c192trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x49e5b36d5800036d094a00010b4252800036cd94a7d5e0016c980678005b2e00005b3652800042cd94a
noncomputable def c192trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7d5edb42d59f5796d0b56049edb42d59f57c2cdb56049edb36d59f57b6cdb56049f0b36d5812796d0b56
noncomputable def c192trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2153815792470) c192trll c192trlr
noncomputable def c192trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x49edb36b6c12796cdadb7d5e5b36b6c1278005adb7d5f0b42d59f578000483019e000162df578005adb
noncomputable def c192trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7d5f0b42b6df57b6d0adb049f0b42b6df5796d0adb049f0b36b6df57c2cdadb049e5b42b6c127b6d0adb
noncomputable def c192trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2153849346779) c192trrl c192trrr
noncomputable def c192tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 79392738134) c192trl c192trr
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23922970) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xb42d66d805b42d06da05b42166b6cd2d9a00140010000), (unpackWindows 8 3 5 0xabeb27d40093eaf049e033c0030000), c192t⟩
theorem c192tlll_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tlll.values = true := by
  decide +kernel
theorem c192tllr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tllr.values = true := by
  decide +kernel
theorem c192tll_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2541238708284) c192tlll c192tllr (by decide +kernel) c192tlll_closed c192tllr_closed
theorem c192tlrl_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tlrl.values = true := by
  decide +kernel
theorem c192tlrr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tlrr.values = true := by
  decide +kernel
theorem c192tlr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2541144991425) c192tlrl c192tlrr (by decide +kernel) c192tlrl_closed c192tlrr_closed
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2541144991669) c192tll c192tlr (by decide +kernel) c192tll_closed c192tlr_closed
theorem c192trll_closed : every (GhostNGram.checkLocal c192M c192S 2) c192trll.values = true := by
  decide +kernel
theorem c192trlr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192trlr.values = true := by
  decide +kernel
theorem c192trl_closed : every (GhostNGram.checkLocal c192M c192S 2) c192trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2153815792470) c192trll c192trlr (by decide +kernel) c192trll_closed c192trlr_closed
theorem c192trrl_closed : every (GhostNGram.checkLocal c192M c192S 2) c192trrl.values = true := by
  decide +kernel
theorem c192trrr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192trrr.values = true := by
  decide +kernel
theorem c192trr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2153849346779) c192trrl c192trrr (by decide +kernel) c192trrl_closed c192trrr_closed
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 79392738134) c192trl c192trr (by decide +kernel) c192trl_closed c192trr_closed
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 2) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23922970) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 787639387
noncomputable def c193tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3c4fcf10fcc433313ccc4ff31030c400313c0c4030c00000030003c30fc31
noncomputable def c193tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcccc3f33030cc3fce0c0cc3c330f33830ce033380c3d3ffc4003d0030833ce
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c193t⟩
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tl.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tr.values = true := by
  decide +kernel
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 2) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 787639427
noncomputable def c194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4031f0c403d0cf0f3c0000cc0f303f3c
noncomputable def c194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333cccce3cf7f3d030bcce
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c194tl c194tr
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c194t⟩
theorem c194tl_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tl.values = true := by
  decide +kernel
theorem c194tr_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tr.values = true := by
  decide +kernel
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 787639447
noncomputable def c195tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f13cfc430f13f0c4ff310f3c400313c0c4033c000000f0003cf00c31
noncomputable def c195tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0cc3f3303f383fce0c0cc30ce0f3380c3d3ffc4003d0030803ce
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c195t⟩
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tl.values = true := by
  decide +kernel
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tr.values = true := by
  decide +kernel
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 2) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 787639467
noncomputable def c196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcce30cf0c2c0f40c2330b031f0c733c000033c00c403d
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c196t⟩
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  decide +kernel
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 787639487
noncomputable def c197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf3f3380c23338c3300f4031f0c4f3c000033cfcf3c3d
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c197t⟩
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  decide +kernel
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 787639567
noncomputable def c198tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xcf58000281936a02da2f2ada80b68bcabd20000a06adada368b4000000004000095a368b4936b68da2d000300b68bc
noncomputable def c198tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x936b68d9b16ada80b66c5002568d9b1400900b66c5936a0001e56ada8000795000c0009e564da80b66c5
noncomputable def c198tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c198tll c198tlr
noncomputable def c198trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x49b1b46d5812696d1b566d5a5b46d580678005b2e00000114c0800016d191a6d5e0016c9800046d194a
noncomputable def c198trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6d5b1b46b6db5696d1adb049b1b46b6db568005adb6d5e000120c067800058b049a0016b6c12696d1adb
noncomputable def c198tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1878719798102) c198trl c198trr
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2944965764805) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x168d805b46d12da200140010000), (unpackWindows 9 3 5 0x55b5936a0049b5780cf6d5a09340030000), c198t⟩
theorem c198tll_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tll.values = true := by
  decide +kernel
theorem c198tlr_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tlr.values = true := by
  decide +kernel
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c198tll c198tlr (by decide +kernel) c198tll_closed c198tlr_closed
theorem c198trl_closed : every (GhostNGram.checkLocal c198M c198S 2) c198trl.values = true := by
  decide +kernel
theorem c198trr_closed : every (GhostNGram.checkLocal c198M c198S 2) c198trr.values = true := by
  decide +kernel
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1878719798102) c198trl c198trr (by decide +kernel) c198trl_closed c198trr_closed
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 2) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2944965764805) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 790839207
noncomputable def c199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf3f3380c23338c333cf7c3d0cf7c31000003100f7f3d
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c199t⟩
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  decide +kernel
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 794039207
noncomputable def c200tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2002da6e6ada8000695000c0009a54000000228100000000402ad4800028133560000a060da8000695
noncomputable def c200tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2002d9b360dada769b9ab6b69da6e6adad9d69b9ab6a02da6e400859d69b9836b675a6e40085a769b9
noncomputable def c200tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2257677150649) c200tlll c200tllr
noncomputable def c200tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x114c0a0dada766cdab6b69d9b36adad9d66cdab6a02d9b3400859d66cd836b6759b340085a766cd
noncomputable def c200tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xab6b6759cd800859d6736836b6759cda0da80b67366d5a0016c980668005b2e000c02d9cdaada80b6736
noncomputable def c200tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23914522) c200tlrl c200tlrr
noncomputable def c200tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2257677149901) c200tll c200tlr
noncomputable def c200trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x41a5b3ad580003ad384200013b4e1080004ece842836b69d9cdaadada767360000eb3a10800016d3842
noncomputable def c200trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6d5aeb4ed59b5696d3b56041aeb4ed59b56ceceb56041aeb3ad59b56baceb56041b3b3ad5810696d3b56
noncomputable def c200trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1878669454166) c200trll c200trlr
noncomputable def c200trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x41aeb3ab6c10696ceadb6d5a5b3ab6c1068005adb6d5b3b4ed59b568000483019a000162db568005adb
noncomputable def c200trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6d5b3b4eb6db56bad3adb041b3b4eb6db5696d3adb041b3b3ab6db56ceceadb041a5b4eb6c106bad3adb
noncomputable def c200trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1878707202779) c200trrl c200trrr
noncomputable def c200tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70546963286) c200trl c200trr
noncomputable def c200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2242340662) c200tl c200tr
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xb4ed675805b4ed375a65b4e7673ace2d9c00140010000), (unpackWindows 8 3 5 0xab6b06d400836ad041a03340030000), c200t⟩
theorem c200tlll_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tlll.values = true := by
  decide +kernel
theorem c200tllr_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tllr.values = true := by
  decide +kernel
theorem c200tll_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2257677150649) c200tlll c200tllr (by decide +kernel) c200tlll_closed c200tllr_closed
theorem c200tlrl_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tlrl.values = true := by
  decide +kernel
theorem c200tlrr_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tlrr.values = true := by
  decide +kernel
theorem c200tlr_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23914522) c200tlrl c200tlrr (by decide +kernel) c200tlrl_closed c200tlrr_closed
theorem c200tl_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2257677149901) c200tll c200tlr (by decide +kernel) c200tll_closed c200tlr_closed
theorem c200trll_closed : every (GhostNGram.checkLocal c200M c200S 2) c200trll.values = true := by
  decide +kernel
theorem c200trlr_closed : every (GhostNGram.checkLocal c200M c200S 2) c200trlr.values = true := by
  decide +kernel
theorem c200trl_closed : every (GhostNGram.checkLocal c200M c200S 2) c200trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1878669454166) c200trll c200trlr (by decide +kernel) c200trll_closed c200trlr_closed
theorem c200trrl_closed : every (GhostNGram.checkLocal c200M c200S 2) c200trrl.values = true := by
  decide +kernel
theorem c200trrr_closed : every (GhostNGram.checkLocal c200M c200S 2) c200trrr.values = true := by
  decide +kernel
theorem c200trr_closed : every (GhostNGram.checkLocal c200M c200S 2) c200trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1878707202779) c200trrl c200trrr (by decide +kernel) c200trrl_closed c200trrr_closed
theorem c200tr_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70546963286) c200trl c200trr (by decide +kernel) c200trl_closed c200trr_closed
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 2) c200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2242340662) c200tl c200tr (by decide +kernel) c200tl_closed c200tr_closed
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 2077239207
noncomputable def c201tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03100cc7ccc0000c4f031f03000cc00000000c030300ccc0
noncomputable def c201tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33d3ccf4003d3c0f7f03d0f3c433f13ccc7f3310c3c43ff1
noncomputable def c201tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c201tll c201tlr
noncomputable def c201trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ce03f383cce3f33bfcce3c33bf0ce003080cc20c3380cce
noncomputable def c201trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30ffcc3ffcf300c3c330f0c3cff0f3fc0cc033303ccc3cf3
noncomputable def c201tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c201trl c201trr
noncomputable def c201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258877) c201tl c201tr
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 4 3 2 0xfcf0c0), c201t⟩
theorem c201tll_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tll.values = true := by
  decide +kernel
theorem c201tlr_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tlr.values = true := by
  decide +kernel
theorem c201tl_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c201tll c201tlr (by decide +kernel) c201tll_closed c201tlr_closed
theorem c201trl_closed : every (GhostNGram.checkLocal c201M c201S 2) c201trl.values = true := by
  decide +kernel
theorem c201trr_closed : every (GhostNGram.checkLocal c201M c201S 2) c201trr.values = true := by
  decide +kernel
theorem c201tr_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c201trl c201trr (by decide +kernel) c201trl_closed c201trr_closed
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 2) c201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258877) c201tl c201tr (by decide +kernel) c201tl_closed c201tr_closed
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 8477239207
noncomputable def c202tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffc4003d3c3c4fcf13cfc4fc313ccc40031000000c003c0c4ff31
noncomputable def c202tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f03c3c3c330cccc3f330cf383fce0030830ce0f3383033
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3133) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c202t⟩
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tl.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tr.values = true := by
  decide +kernel
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 2) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3133) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 14877239207
noncomputable def c203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf7c3d0cf4f3d00c7c310000cc0f30003d
noncomputable def c203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff3cc33f3cffc33333bcce30cccf3
noncomputable def c203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c203tl c203tr
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c203t⟩
theorem c203tl_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tl.values = true := by
  decide +kernel
theorem c203tr_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tr.values = true := by
  decide +kernel
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c203tl c203tr (by decide +kernel) c203tl_closed c203tr_closed
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 819639227
noncomputable def c204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc03d0308cfe0f30031000000c0333c31
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c204t⟩
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  decide +kernel
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 819639327
noncomputable def c205tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc40c313f0c4ff3103f300031000000f0000f30f031
noncomputable def c205tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f330fff830330f0cc30fe000f40c3d003083cfe
noncomputable def c205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c205tl c205tr
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c205t⟩
theorem c205tl_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tl.values = true := by
  decide +kernel
theorem c205tr_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tr.values = true := by
  decide +kernel
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 2) c205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c205tl c205tr (by decide +kernel) c205tl_closed c205tr_closed
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 819639427
noncomputable def c206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310ff0ffcfff0cfc0003c00f0f3cfc
noncomputable def c206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfcfe30cc0c200f4c3df0f4cfe
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c206t⟩
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tl.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tr.values = true := by
  decide +kernel
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 819639467
noncomputable def c207t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c233fbc3100003fc00c403d
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c207t⟩
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  decide +kernel
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 8509239207
noncomputable def c208tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf4ff313cfc4fff13c0c40c31000000f00000c4fc31
noncomputable def c208tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf0f0cc3f3300f3c3ffe0030830fe0f3f83033
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3133) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c208t⟩
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tl.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tr.values = true := by
  decide +kernel
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 2) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3133) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 1053239267
noncomputable def c209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf433100f43cc00000c00330031
noncomputable def c209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc3333ccc033003830e0338c33
noncomputable def c209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c209tl c209tr
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c209t⟩
theorem c209tl_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tl.values = true := by
  decide +kernel
theorem c209tr_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tr.values = true := by
  decide +kernel
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c209tl c209tr (by decide +kernel) c209tl_closed c209tr_closed
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 1075639267
noncomputable def c210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d00c433100f40cc00000c00f003cc
noncomputable def c210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf3333cc3fe00f833e03f8c33
noncomputable def c210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c210tl c210tr
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c210t⟩
theorem c210tl_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tl.values = true := by
  decide +kernel
theorem c210tr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tr.values = true := by
  decide +kernel
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c210tl c210tr (by decide +kernel) c210tl_closed c210tr_closed
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 1085239267
noncomputable def c211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc20cc403d0cf43cc00003c00330031
noncomputable def c211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff303cccf30fccc330cf80fe0ff8f33
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c211t⟩
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tl.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tr.values = true := by
  decide +kernel
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 6144439287
noncomputable def c212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc200cc33100f433d03303cc00000c00f00031
noncomputable def c212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c00f0c3c0cf33cc3f30cccf3303ccff3
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c212t⟩
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tl.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tr.values = true := by
  decide +kernel
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 1024439327
noncomputable def c213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30308c333ccc03100f40cc00003000f3033d
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c213t⟩
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  decide +kernel
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 1024439347
noncomputable def c214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30308c333ccc33100f43cc00000cc00c433d
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c214t⟩
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  decide +kernel
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 3584439367
noncomputable def c215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f70f100f703d00c703100000ccc3300f1
noncomputable def c215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303f3c23f08c33c308cc2cc08f0203083c2
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c215t⟩
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tl.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tr.values = true := by
  decide +kernel
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 4864439367
noncomputable def c216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f70f100f703d00c703100000ccc3300f1
noncomputable def c216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33303c3c2cf08fc2030b0c20c0b3023c08cc2
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c216t⟩
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tl.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tr.values = true := by
  decide +kernel
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 17664439367
noncomputable def c217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c020c080fd00f703dc3f703103c70cc00000cc00c70f1
noncomputable def c217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc3fcf08fc2ff08cc2f3080c23c0bf02c3083c2
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c217t⟩
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tl.values = true := by
  decide +kernel
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tr.values = true := by
  decide +kernel
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 1024439387
noncomputable def c218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff30ccc0c230ccf3300f40310cc40cc00000c00f3033d
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c218t⟩
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  decide +kernel
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 1024439527
noncomputable def c219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fccc330cf40c23ccc0310cc40fc00003c00ff003d
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c219t⟩
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  decide +kernel
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 15104439547
noncomputable def c220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f4cfd30f43f100f7c3dfff0cfcf3f3c3c0003c0003f0031
noncomputable def c220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff30ffc3ff3fc3c230cfffd0ff4ffd030bc33
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c220t⟩
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tl.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tr.values = true := by
  decide +kernel
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 16384439547
noncomputable def c221tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff4003d3c0f7f03dfc3f000310000000fc3c3f003f1
noncomputable def c221tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fffc0cc30ff3c3fc0fc23cff7f3fd003083033
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c221t⟩
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tl.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tr.values = true := by
  decide +kernel
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 2) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 18944439547
noncomputable def c222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff403d03f43fdf3f003100000fc33f03f1
noncomputable def c222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0ccc3f03083c230cfc3f
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c222t⟩
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tl.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tr.values = true := by
  decide +kernel
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 3584439567
noncomputable def c223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f403dc0f403100000fcc3f3031
noncomputable def c223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cfc230cc3c2030b0c2330b3c2
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c223t⟩
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tl.values = true := by
  decide +kernel
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tr.values = true := by
  decide +kernel
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 4864439567
noncomputable def c224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd00f703d03f403100000fcc3f3031
noncomputable def c224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cfc230cc3c2030b0c2330b3c2
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c224t⟩
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tl.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tr.values = true := by
  decide +kernel
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 17664439567
noncomputable def c225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00b03d03f70fd00c703100000fcc3f003d
noncomputable def c225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f3f0bfc230cc3c2c308cc2f30b3c2
noncomputable def c225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c225tl c225tr
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c225t⟩
theorem c225tl_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tl.values = true := by
  decide +kernel
theorem c225tr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tr.values = true := by
  decide +kernel
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c225tl c225tr (by decide +kernel) c225tl_closed c225tr_closed
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 1024439587
noncomputable def c226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfccff33ccc0c230cccf300f40310cc40fc00003c00ff033d
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c226t⟩
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  decide +kernel
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 2387639207
noncomputable def c227tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0c43331000c43031030c4c30030300cc0000000c00000c00ccc0
noncomputable def c227tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03c330f0f0cc33330c03c00ce033380cfd030f400fd003083033
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c227t⟩
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tl.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tr.values = true := by
  decide +kernel
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 2) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 2394039207
noncomputable def c228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33303c3c20c080c203380f100f4031000300030c40fd
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c228t⟩
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  decide +kernel
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 2397239207
noncomputable def c229tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3d0c0c43331033c4ccc000000c000303000031
noncomputable def c229tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f0c0cc03330c03c00ce033f400c200f080cce
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c229t⟩
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tl.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tr.values = true := by
  decide +kernel
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 2) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 2426039207
noncomputable def c230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33303c0c20f080fe30c403d000300000c40fd
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c230t⟩
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  decide +kernel
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 6227639207
noncomputable def c231tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f13fc4cf103c70f10fc4031c0c730000003003c00c31
noncomputable def c231tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c23f08cc2030b0c20f0b0fd0ff733dc0f433d03f73fd
noncomputable def c231tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c231tll c231tlr
noncomputable def c231trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf30fcc0f3ccccf33c3cf03330cf3cec3383ce00cc333
noncomputable def c231trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cf3f3cccf033f0cf0f3c30fcc3f00f3fcc00f303cf0f
noncomputable def c231tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c231trl c231trr
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c231t⟩
theorem c231tll_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tll.values = true := by
  decide +kernel
theorem c231tlr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tlr.values = true := by
  decide +kernel
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c231tll c231tlr (by decide +kernel) c231tll_closed c231tlr_closed
theorem c231trl_closed : every (GhostNGram.checkLocal c231M c231S 1) c231trl.values = true := by
  decide +kernel
theorem c231trr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231trr.values = true := by
  decide +kernel
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c231trl c231trr (by decide +kernel) c231trl_closed c231trr_closed
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 6259639207
noncomputable def c232tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc73f1c3c4f3103c4cf10cc4031c0c73c000003c03f03331
noncomputable def c232tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c2cf0b0c2cff40c233080fdc3f433d00f703dccf43fd
noncomputable def c232tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c232tll c232tlr
noncomputable def c232trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cc3f303cf3333ccf0f330cc033c0cc3fe03fb0fecff8333
noncomputable def c232trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cf3f3cccf033f0cf0f3c30fcc3f00f3fcc00f303cf0f
noncomputable def c232tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c232trl c232trr
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c232t⟩
theorem c232tll_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tll.values = true := by
  decide +kernel
theorem c232tlr_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tlr.values = true := by
  decide +kernel
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c232tll c232tlr (by decide +kernel) c232tll_closed c232tlr_closed
theorem c232trl_closed : every (GhostNGram.checkLocal c232M c232S 1) c232trl.values = true := by
  decide +kernel
theorem c232trr_closed : every (GhostNGram.checkLocal c232M c232S 1) c232trr.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c232trl c232trr (by decide +kernel) c232trl_closed c232trr_closed
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 1155639527
noncomputable def c233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33103f03fc00c403c00000c00f0033c
noncomputable def c233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf3333cc3ce0cf40c20338c33
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c233t⟩
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tl.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tr.values = true := by
  decide +kernel
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 21645239207
noncomputable def c234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xce00f433d030803100000c00f00331
noncomputable def c234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33f03fcff330ccf3333cc03f
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c234t⟩
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tl.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tr.values = true := by
  decide +kernel
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 1171639207
noncomputable def c235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30f38c333ccc33d0308031000030000f40ce
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c235t⟩
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  decide +kernel
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 1174839207
noncomputable def c236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30f38c333ccc33d0308331000003100f40ce
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c236t⟩
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  decide +kernel
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 2458039207
noncomputable def c237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33303c3c20c080c203380f100f4031000300030c40fd
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c237t⟩
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  decide +kernel
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 1181239207
noncomputable def c238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff330cc3333ccc0c2033803d00000310cf43ce
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c238t⟩
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  decide +kernel
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 1187639527
noncomputable def c239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3133f03fc3ff0f3c00003c030f00fc
noncomputable def c239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff330ccf3333cc0fe00f433d03083fe
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c239t⟩
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tl.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tr.values = true := by
  decide +kernel
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 1203639207
noncomputable def c240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fccc3303f83fe3ccc03d0cf403100003c00cc40c2
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c240t⟩
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  decide +kernel
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 2490039207
noncomputable def c241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33303c0c20f080fe30c403d000300000c40fd
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c241t⟩
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  decide +kernel
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 2496439527
noncomputable def c242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33103f03fc00c403c00000c00f0033c
noncomputable def c242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3033cf330cf40c230cccf3
noncomputable def c242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c242tl c242tr
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c242t⟩
theorem c242tl_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tl.values = true := by
  decide +kernel
theorem c242tr_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tr.values = true := by
  decide +kernel
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c242tl c242tr (by decide +kernel) c242tl_closed c242tr_closed
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 5107639207
noncomputable def c243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e00f433d030803100000c00f00331
noncomputable def c243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3033cf3303f83fe30cccf3
noncomputable def c243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c243tl c243tr
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c243t⟩
theorem c243tl_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tl.values = true := by
  decide +kernel
theorem c243tr_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tr.values = true := by
  decide +kernel
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c243tl c243tr (by decide +kernel) c243tl_closed c243tr_closed
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 8896439207
noncomputable def c244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf3ccccf33fcc33d0308031000030000f4c33
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c244t⟩
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  decide +kernel
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 15296439527
noncomputable def c245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3133f03fc3ff0f3c00003c030f00fc
noncomputable def c245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33ccff303fcc3300f433d0308f33
noncomputable def c245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c245tl c245tr
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c245t⟩
theorem c245tl_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tl.values = true := by
  decide +kernel
theorem c245tr_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tr.values = true := by
  decide +kernel
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c245tl c245tr (by decide +kernel) c245tl_closed c245tr_closed
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 21696439207
noncomputable def c246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffccf330ccf333fcc03d0cf403100003c00cc40c2
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c246t⟩
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  decide +kernel
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 83679447
noncomputable def c247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc303383ce0cf4ff100f40c23cc403130c403c00003000cf0cf1
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c247t⟩
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  decide +kernel
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 86879447
noncomputable def c248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc303383ce0cf4ff100f40c23cc4c310cc433c000003c00c4cf1
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c248t⟩
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  decide +kernel
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 93279447
noncomputable def c249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3100c4c310cc403c00000c00f0033c
noncomputable def c249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c3ce0c0c0c23fc403d0cf40ce
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c249t⟩
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tl.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tr.values = true := by
  decide +kernel
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 115679447
noncomputable def c250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c0fe0ff833d3fc403d0308f3130c43310cf00000f0003c00c4cf1
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c250t⟩
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  decide +kernel
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 83679487
noncomputable def c251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c4f3100c433cccf303100f0f00c3003000003000cc0303c
noncomputable def c251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3330cf03c338c03030f0c2330b33dc0f433d03080ce
noncomputable def c251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c251tl c251tr
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c251t⟩
theorem c251tl_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tl.values = true := by
  decide +kernel
theorem c251tr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tr.values = true := by
  decide +kernel
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c251tl c251tr (by decide +kernel) c251tl_closed c251tr_closed
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 86879487
noncomputable def c252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc4f3130c4031c0c43310cf003cc0f33000003000c30333c
noncomputable def c252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3330cf03c338c03030f0c2330b33dc0f433d03080ce
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c252t⟩
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tl.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tr.values = true := by
  decide +kernel
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 93279487
noncomputable def c253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf310cc7331c0c733c00c4c31c0f30c000f33000003000030033c
noncomputable def c253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc3030f0c3cc0cc030c0cf03033b0c2330b33dc0f433d030b0ce
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c253t⟩
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tl.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tr.values = true := by
  decide +kernel
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 723679227
noncomputable def c254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf303080ce00f4c313cc433d3c330c030303000003000cc00031
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c254t⟩
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  decide +kernel
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 726879227
noncomputable def c255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf303080ce00f43313cc433d00c4c0c3c333000003000c300c31
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c255t⟩
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  decide +kernel
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 733279227
noncomputable def c256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc0ce0ccc33d3cc403d03080313030f0cc300000c0033003300c31
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c256t⟩
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  decide +kernel
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 755679227
noncomputable def c257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c333c030330c00003000cc003c0
noncomputable def c257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0c203f803d30c43313cc433d
noncomputable def c257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c257tl c257tr
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c257t⟩
theorem c257tl_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tl.values = true := by
  decide +kernel
theorem c257tr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tr.values = true := by
  decide +kernel
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c257tl c257tr (by decide +kernel) c257tl_closed c257tr_closed
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part069

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part069
noncomputable def c258M : Machine 4 := unpackMachine4 758879227
noncomputable def c258tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b2b217972cb3ad95e5cb2ceb000872cacac0021cb2ceb217972c959c0001081d590000420000000004001590000408759c00010825590000420
noncomputable def c258tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d67010bb64959c042ed9000ae579944b3ab95e6512b2ae579944002a85e6512ceaa179944002a000a512cea8008944acaa0022512b2aa179944
noncomputable def c258tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2966586627884) c258tlll c258tllr
noncomputable def c258tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x6579281000c000a2565592f2bb6400000008a040002179281959cbcaed901592f2bb647564042ed92559010bb64759cbcaed91d592f2bb64
noncomputable def c258tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ceb21795b9acac85e56e6b2665798adb3ac00216e6b2b00085b9b39885e62b6b2621798ad000d95e6256ce600088adac9800222b6ce665798ad
noncomputable def c258tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 840407189) c258tlrl c258tlrr
noncomputable def c258tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 92611328868) c258tll c258tlr
noncomputable def c258trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b2ae5795c900000114c0ab2aa1795c9002b95e5726ceae5795c9acaa002172400aa1795c9acad95e56e400a80085c9b3aa0021726ceaa1795c9
noncomputable def c258trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1592f2bcd67564bcaf3580002f2bcd6759cbcaf35a5672f2bcd60564042f359d59010bcd60000042f359d67010bcd6959c042f35a559010bcd6
noncomputable def c258trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 49435394) c258trll c258trlr
noncomputable def c258trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x25592f2b65a00000146a6e5672f2b65a0564bcad969d592f2b65a7564042d96a559010b65a759c042d96a567010b65a0564042d969d672f2b65a
noncomputable def c258trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9564bcc6ace5672f31ab30564bcc6acdd592f31ab375640446ace5590111ab3759c0446ace5670111ab305640446acdd672f31ab3
noncomputable def c258trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 49486491) c258trrl c258trrr
noncomputable def c258tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2566560857302) c258trl c258trr
noncomputable def c258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3086845711801) c258tl c258tr
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x195e50bcaf2b021600200010000), (unpackWindows 11 3 5 0x1595aceb5655b3aa00565593ab205652b39d670000), c258t⟩
theorem c258tlll_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tlll.values = true := by
  decide +kernel
theorem c258tllr_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tllr.values = true := by
  decide +kernel
theorem c258tll_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2966586627884) c258tlll c258tllr (by decide +kernel) c258tlll_closed c258tllr_closed
theorem c258tlrl_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tlrl.values = true := by
  decide +kernel
theorem c258tlrr_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tlrr.values = true := by
  decide +kernel
theorem c258tlr_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 840407189) c258tlrl c258tlrr (by decide +kernel) c258tlrl_closed c258tlrr_closed
theorem c258tl_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 92611328868) c258tll c258tlr (by decide +kernel) c258tll_closed c258tlr_closed
theorem c258trll_closed : every (GhostNGram.checkLocal c258M c258S 2) c258trll.values = true := by
  decide +kernel
theorem c258trlr_closed : every (GhostNGram.checkLocal c258M c258S 2) c258trlr.values = true := by
  decide +kernel
theorem c258trl_closed : every (GhostNGram.checkLocal c258M c258S 2) c258trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 49435394) c258trll c258trlr (by decide +kernel) c258trll_closed c258trlr_closed
theorem c258trrl_closed : every (GhostNGram.checkLocal c258M c258S 2) c258trrl.values = true := by
  decide +kernel
theorem c258trrr_closed : every (GhostNGram.checkLocal c258M c258S 2) c258trrr.values = true := by
  decide +kernel
theorem c258trr_closed : every (GhostNGram.checkLocal c258M c258S 2) c258trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 49486491) c258trrl c258trrr (by decide +kernel) c258trrl_closed c258trrr_closed
theorem c258tr_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2566560857302) c258trl c258trr (by decide +kernel) c258trl_closed c258trr_closed
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 2) c258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3086845711801) c258tl c258tr (by decide +kernel) c258tl_closed c258tr_closed
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 704479287
noncomputable def c259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f703100f7c0c0000c003030031
noncomputable def c259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333cf033c308cc2f3080f3
noncomputable def c259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c259tl c259tr
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c259t⟩
theorem c259tl_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tl.values = true := by
  decide +kernel
theorem c259tr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tr.values = true := by
  decide +kernel
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c259tl c259tr (by decide +kernel) c259tl_closed c259tr_closed
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 8384479427
noncomputable def c260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf03080f30cf403d30f4f3d3cf3cc030f03000003c00fc00031
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c260t⟩
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  decide +kernel
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 9664479427
noncomputable def c261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf03080f30cf403d30f4f3d00c4c3c3cf3f000003c00f300331
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c261t⟩
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  decide +kernel
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 21184479427
noncomputable def c262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf3fc030f3cc00003c00fc003c0
noncomputable def c262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0c203cc33d0cc403d30f4f3d
noncomputable def c262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c262tl c262tr
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c262t⟩
theorem c262tl_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tl.values = true := by
  decide +kernel
theorem c262tr_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tr.values = true := by
  decide +kernel
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c262tl c262tr (by decide +kernel) c262tl_closed c262tr_closed
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 22464479427
noncomputable def c263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f43f1fff003100f4cfcf3f0c3c0003c00f0f0ffc
noncomputable def c263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc3c203cfffd0ff4ffd03083f3
noncomputable def c263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c263tl c263tr
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c263t⟩
theorem c263tl_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tl.values = true := by
  decide +kernel
theorem c263tr_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tr.values = true := by
  decide +kernel
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c263tl c263tr (by decide +kernel) c263tl_closed c263tr_closed
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 723679447
noncomputable def c264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf100c7c31fcc433c000030030f0f3c
noncomputable def c264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf333383ce3f3833d3fc7ff100f40c2
noncomputable def c264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c264tl c264tr
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c264t⟩
theorem c264tl_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tl.values = true := by
  decide +kernel
theorem c264tr_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tr.values = true := by
  decide +kernel
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c264tl c264tr (by decide +kernel) c264tl_closed c264tr_closed
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 726879447
noncomputable def c265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f380f3030803d0cf4ccef3c7c31fcc4f3c0000c3c00c7ff1
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c265t⟩
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  decide +kernel
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 730079447
noncomputable def c266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c4331fcc40310000c3c3cf3c31
noncomputable def c266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cccce3f380c200f433d000830e
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c266t⟩
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tl.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tr.values = true := by
  decide +kernel
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 8384479487
noncomputable def c267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3d30f7f3c0cf0f3c00c7cc030f03000003c00fc03c3c
noncomputable def c267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf33cfcf3033fc33fccff3d0cf4f3d03080f3
noncomputable def c267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c267tl c267tr
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c267t⟩
theorem c267tl_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tl.values = true := by
  decide +kernel
theorem c267tr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tr.values = true := by
  decide +kernel
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c267tl c267tr (by decide +kernel) c267tl_closed c267tr_closed
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 9664479487
noncomputable def c268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf4c3dfcf00310cc4c3cf0f3f000003c00f300f3c
noncomputable def c268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33c0f3f3cc0cf030bc330cf4f3dfcf7f33
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c268t⟩
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tl.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tr.values = true := by
  decide +kernel
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 21184479487
noncomputable def c269tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cff00c3cf0f3cc00003c00fc003c0
noncomputable def c269tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40310cc4ffc33f3cfc0ff3ffc
noncomputable def c269tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c269tll c269tlr
noncomputable def c269trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc33fccff3df0f433d3cf40c2
noncomputable def c269trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffc0ffffcfc3ffcfccff
noncomputable def c269tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c269trl c269trr
noncomputable def c269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c269tl c269tr
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c269t⟩
theorem c269tll_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tll.values = true := by
  decide +kernel
theorem c269tlr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tlr.values = true := by
  decide +kernel
theorem c269tl_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c269tll c269tlr (by decide +kernel) c269tll_closed c269tlr_closed
theorem c269trl_closed : every (GhostNGram.checkLocal c269M c269S 1) c269trl.values = true := by
  decide +kernel
theorem c269trr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269trr.values = true := by
  decide +kernel
theorem c269tr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c269trl c269trr (by decide +kernel) c269trl_closed c269trr_closed
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c269tl c269tr (by decide +kernel) c269tl_closed c269tr_closed
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 22464479487
noncomputable def c270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fd03f4c3df0f4cfd0fc4ffc00c4c3c0003c0033f003d
noncomputable def c270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc0f30fcc3c2fff40c2f0cfc3f
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c270t⟩
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tl.values = true := by
  decide +kernel
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tr.values = true := by
  decide +kernel
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 835679327
noncomputable def c271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0c230380ce00c4c310003000003003d
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c271t⟩
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  decide +kernel
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 835679427
noncomputable def c272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce03cc03d0308c0e00f003100030003000c31
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c272t⟩
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  decide +kernel
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 835679527
noncomputable def c273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3100f033c00c40c00003000cc030c0
noncomputable def c273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf0e03380c23cc403d0cf4c0e
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c273t⟩
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tl.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tr.values = true := by
  decide +kernel
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 8547679207
noncomputable def c274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3cf80f3030833d3cf4c3e00f7cc000c43000003c00fc00c3d
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c274t⟩
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  decide +kernel
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 9827679207
noncomputable def c275t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3cf80f3030833d3cf4c3e00f40310cc7f000003c00f300c3d
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c275t⟩
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  decide +kernel
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 21347679207
noncomputable def c276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc7fc000c7cc00003c00fc003c0
noncomputable def c276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3e03cc0c230f433d3cf4c3e
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c276t⟩
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tl.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tr.values = true := by
  decide +kernel
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 2195679207
noncomputable def c277t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f03ccc0f030803d0cf40ce30c70c000c43000003000cc00f31
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c277t⟩
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  decide +kernel
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 2198879207
noncomputable def c278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f03ccc0f030803d0cf40ce0cc403130c73000003000c300f31
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c278t⟩
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  decide +kernel
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 2205279207
noncomputable def c279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc403df0c43313cc70c000c730000030000300c31
noncomputable def c279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f303fc0f0c3c33303cccce03080cef338cf3
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c279t⟩
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tl.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tr.values = true := by
  decide +kernel
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 2227679207
noncomputable def c280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c73c000c70c00003000cc003c0
noncomputable def c280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c0f3303c0c23cc403d0cf40fe
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c280t⟩
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tl.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tr.values = true := by
  decide +kernel
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 14976479327
noncomputable def c281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f03fcc3d03080f330300310003c00003003d
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c281t⟩
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  decide +kernel
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 14976479527
noncomputable def c282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4c3c3cf00fcf3003c00003c00fc03fc0
noncomputable def c282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03ccc3f3cfcf3d00f4c3d0cf40c2
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c282t⟩
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tl.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tr.values = true := by
  decide +kernel
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 21376479387
noncomputable def c283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf433100f4ccc00000c00330031
noncomputable def c283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f0ccc0f333cfc3f
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c283t⟩
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tl.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tr.values = true := by
  decide +kernel
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 21376479427
noncomputable def c284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4c3c3cf00fcf3003c00003c00fc03fc0
noncomputable def c284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03ccc3f3cfcf3d00f4c3d0cf40c2
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c284t⟩
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tl.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tr.values = true := by
  decide +kernel
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part069
