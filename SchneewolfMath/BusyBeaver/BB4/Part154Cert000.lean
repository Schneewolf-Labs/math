import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part154
noncomputable def c0M : Machine 4 := unpackMachine4 835596777
noncomputable def c0tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc02f0080cd003700dc33703103c403c00c0c3030f30f1
noncomputable def c0tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf33fccc33330cfc33cccf0ce00cfcc2c308cc2033b033
noncomputable def c0t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c0tl c0tr
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c0t⟩
theorem c0tl_closed : every (GhostNGram.checkLocal c0M c0S 1) c0tl.values = true := by
  decide +kernel
theorem c0tr_closed : every (GhostNGram.checkLocal c0M c0S 1) c0tr.values = true := by
  decide +kernel
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c0tl c0tr (by decide +kernel) c0tl_closed c0tr_closed
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 15363908777
noncomputable def c1tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4cfc30c40f100f0c3c00c3c3003c00fc
noncomputable def c1tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03383ce00fc00e33340c20f0830e
noncomputable def c1t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1tl c1tr
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1t⟩
theorem c1tl_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tl.values = true := by
  decide +kernel
theorem c1tr_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tr.values = true := by
  decide +kernel
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1tl c1tr (by decide +kernel) c1tl_closed c1tr_closed
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 15363916777
noncomputable def c2tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4c3103c70f1c0f0c3c00c3c3000f3c3c
noncomputable def c2tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfc03fc0fc33f033b0ce030b0c23308cce
noncomputable def c2t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2tl c2tr
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2t⟩
theorem c2tl_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tl.values = true := by
  decide +kernel
theorem c2tr_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tr.values = true := by
  decide +kernel
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2tl c2tr (by decide +kernel) c2tl_closed c2tr_closed
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 15363996777
noncomputable def c3t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0ffccfd03080ce30f0c3100c3c3000f00f1
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3t⟩
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  decide +kernel
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 3844436777
noncomputable def c4tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c73313cc7f3100f0c3c00c0cf0f3c0331
noncomputable def c4tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cec338ccf030b0c2cff4ffdfff700e
noncomputable def c4t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4tl c4tr
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4t⟩
theorem c4tl_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tl.values = true := by
  decide +kernel
theorem c4tr_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tr.values = true := by
  decide +kernel
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4tl c4tr (by decide +kernel) c4tl_closed c4tr_closed
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 836476777
noncomputable def c5tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f03fc30f000c3030ccc0cf0
noncomputable def c5tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f3f3cc3f333c30f3c3c0cf0f3c
noncomputable def c5tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12348) c5tll c5tlr
noncomputable def c5trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30833d0ff4cf1fff033103c4ff1
noncomputable def c5trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccfce03cc0ce3f08c0e3c38cce
noncomputable def c5tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c5trl c5trr
noncomputable def c5t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c5tl c5tr
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c5t⟩
theorem c5tll_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tll.values = true := by
  decide +kernel
theorem c5tlr_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tlr.values = true := by
  decide +kernel
theorem c5tl_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12348) c5tll c5tlr (by decide +kernel) c5tll_closed c5tlr_closed
theorem c5trl_closed : every (GhostNGram.checkLocal c5M c5S 1) c5trl.values = true := by
  decide +kernel
theorem c5trr_closed : every (GhostNGram.checkLocal c5M c5S 1) c5trr.values = true := by
  decide +kernel
theorem c5tr_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c5trl c5trr (by decide +kernel) c5trl_closed c5trr_closed
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c5tl c5tr (by decide +kernel) c5tl_closed c5tr_closed
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 132644777
noncomputable def c6t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30303080ce30f003000f00f1
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c6t⟩
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  decide +kernel
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 708740777
noncomputable def c7t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3383330ff4cfdf3f40c203c4c3cf0c4cf000c3c3000f3c3d
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c7t⟩
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  decide +kernel
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 2052644777
noncomputable def c8tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff0ffcf3f30fc33f03fcf0f303c30f03f000c00f000f00fc
noncomputable def c8tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc30f0f380ce3338fce0f080c233083f103c4cf13fc4fc2
noncomputable def c8t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c8tl c8tr
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c8t⟩
theorem c8tl_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tl.values = true := by
  decide +kernel
theorem c8tr_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tr.values = true := by
  decide +kernel
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c8tl c8tr (by decide +kernel) c8tl_closed c8tr_closed
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 3332644777
noncomputable def c9t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330c3c0ce0308cc2333bc3c03c703c00c003c30f0cf1
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c9t⟩
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  decide +kernel
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 4612644777
noncomputable def c10t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330c3c0ce0308cc2333bc3c03c703c00c003c30f0cf1
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c10t⟩
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  decide +kernel
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 8452644777
noncomputable def c11tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf033cccf0c3c00c003cc0f3c3c
noncomputable def c11tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ccce0ccccc203c4cf103080ce
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c11t⟩
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tl.values = true := by
  decide +kernel
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tr.values = true := by
  decide +kernel
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 16132644777
noncomputable def c12t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330cfc0ce0308cc2333bc3c03c703c00c003c30f0cf1
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c12t⟩
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  decide +kernel
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 17412644777
noncomputable def c13t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330cfc0ce0308cc2333bc3c03c703c00c003c30f0cf1
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c13t⟩
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  decide +kernel
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 21252644777
noncomputable def c14tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcff3cfc0ff30fcfcf00fc33f333cf0f033cc0f003003c003c30f0f3c
noncomputable def c14tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3f383333338fc203383ce3308ff10308cf1fff00f10fc43c2
noncomputable def c14t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c14tl c14tr
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c14t⟩
theorem c14tl_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tl.values = true := by
  decide +kernel
theorem c14tr_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tr.values = true := by
  decide +kernel
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c14tl c14tr (by decide +kernel) c14tl_closed c14tr_closed
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 22532644777
noncomputable def c15tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf033cccf0c3c00c003cc0f3c3c
noncomputable def c15tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccce0ccccc203c4cf103080ce
noncomputable def c15t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c15tl c15tr
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c15t⟩
theorem c15tl_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tl.values = true := by
  decide +kernel
theorem c15tr_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tr.values = true := by
  decide +kernel
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c15tl c15tr (by decide +kernel) c15tl_closed c15tr_closed
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 23812644777
noncomputable def c16tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf033cccf0c3c00c003cc0f3c3c
noncomputable def c16tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccce0ccccc203c4cf103080ce
noncomputable def c16t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c16tl c16tr
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c16t⟩
theorem c16tl_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tl.values = true := by
  decide +kernel
theorem c16tr_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tr.values = true := by
  decide +kernel
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c16tl c16tr (by decide +kernel) c16tl_closed c16tr_closed
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 3396644777
noncomputable def c17t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f33080ce0ccc0f100c003c30f00c2
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c17t⟩
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  decide +kernel
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 16196644777
noncomputable def c18t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330cfc0ce0308cc2333bc3c03c703c00c003c30f0cf1
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c18t⟩
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  decide +kernel
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 8580644777
noncomputable def c19t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f033833333cc0f100c003c30f00c2
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c19t⟩
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  decide +kernel
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 21380644777
noncomputable def c20tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc20ff0ffc03c40fc00c003c30f0cfc
noncomputable def c20tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccf303383ce0cccff3
noncomputable def c20t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c20tl c20tr
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c20t⟩
theorem c20tl_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tl.values = true := by
  decide +kernel
theorem c20tr_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tr.values = true := by
  decide +kernel
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c20tl c20tr (by decide +kernel) c20tl_closed c20tr_closed
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 3845196777
noncomputable def c21t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0c3c0f233340320338c3103c403c00c3c3030f0c0d
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c21t⟩
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  decide +kernel
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 10245196777
noncomputable def c22tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c4c3c0cf0f3cf3c3ff000c3c30fcc003c
noncomputable def c22tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c0f2033800f3334fcd03c4c0d3c34032
noncomputable def c22t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c22tl c22tr
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c22t⟩
theorem c22tl_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tl.values = true := by
  decide +kernel
theorem c22tr_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tr.values = true := by
  decide +kernel
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c22tl c22tr (by decide +kernel) c22tl_closed c22tr_closed
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 15365196777
noncomputable def c23tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0df034cf1f0c40f1f3c4c3cf0f003c00c3c30c0f0c31
noncomputable def c23tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3f00fcc3f0cfc0ce3338cf2f3340f2f3cbcce
noncomputable def c23t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c23tl c23tr
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c23t⟩
theorem c23tl_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tl.values = true := by
  decide +kernel
theorem c23tr_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tr.values = true := by
  decide +kernel
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c23tl c23tr (by decide +kernel) c23tl_closed c23tr_closed
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 16645196777
noncomputable def c24tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd30c8c0df034ccd30f3c3100c3c3000f00f1
noncomputable def c24tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f033803f03c8cf2f3c8c3f
noncomputable def c24t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c24tl c24tr
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c24t⟩
theorem c24tl_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tl.values = true := by
  decide +kernel
theorem c24tr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tr.values = true := by
  decide +kernel
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c24tl c24tr (by decide +kernel) c24tl_closed c24tr_closed
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 10245276777
noncomputable def c25tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fc30f3c3c03f003c00c00f00fc303c
noncomputable def c25tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff103c4cf10fc4ffcf3f03fccff3ffc
noncomputable def c25tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c25tll c25tlr
noncomputable def c25trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20cc80f233c8ffdf0f4cfdf3f7ffd
noncomputable def c25trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf033cccf0f3c3ce0c380ce3338fce
noncomputable def c25tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c25trl c25trr
noncomputable def c25t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c25tl c25tr
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c25t⟩
theorem c25tll_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tll.values = true := by
  decide +kernel
theorem c25tlr_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tlr.values = true := by
  decide +kernel
theorem c25tl_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c25tll c25tlr (by decide +kernel) c25tll_closed c25tlr_closed
theorem c25trl_closed : every (GhostNGram.checkLocal c25M c25S 1) c25trl.values = true := by
  decide +kernel
theorem c25trr_closed : every (GhostNGram.checkLocal c25M c25S 1) c25trr.values = true := by
  decide +kernel
theorem c25tr_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c25trl c25trr (by decide +kernel) c25trl_closed c25trr_closed
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c25tl c25tr (by decide +kernel) c25tl_closed c25tr_closed
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 14085508777
noncomputable def c26tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc0f0c3cf0f30f000c3c3003c003c
noncomputable def c26tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf337ff133343f133f3cfc03c4ff1
noncomputable def c26tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c26tll c26tlr
noncomputable def c26trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xce0c38f0efc38ff233cbcf20fcbff2
noncomputable def c26trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fffcef3383ce3f38c3f
noncomputable def c26tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c26trl c26trr
noncomputable def c26t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c26tl c26tr
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c26t⟩
theorem c26tll_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tll.values = true := by
  decide +kernel
theorem c26tlr_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tlr.values = true := by
  decide +kernel
theorem c26tl_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c26tll c26tlr (by decide +kernel) c26tll_closed c26tlr_closed
theorem c26trl_closed : every (GhostNGram.checkLocal c26M c26S 1) c26trl.values = true := by
  decide +kernel
theorem c26trr_closed : every (GhostNGram.checkLocal c26M c26S 1) c26trr.values = true := by
  decide +kernel
theorem c26tr_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c26trl c26trr (by decide +kernel) c26trl_closed c26trr_closed
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c26tl c26tr (by decide +kernel) c26tl_closed c26tr_closed
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 14085596777
noncomputable def c27tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c80f233c8cfdf3f00f1f3f70fcf0f00fcc0f0030f0c003c30f0cfc
noncomputable def c27tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fcc3ff0ffcff3f3bcce0f380ce3fcbff2333bfce
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c27t⟩
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tl.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tr.values = true := by
  decide +kernel
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 15365508777
noncomputable def c28tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcc3f303c30f3c3c03c30f000c3030f0c003c
noncomputable def c28tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334ff1ffc7c0d33c7cf1f3f3c3103c43f1
noncomputable def c28tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c28tll c28tlr
noncomputable def c28trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c38c0ef03830e0fc8ff203c8cf2f3cbff2
noncomputable def c28trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccff0f38fce0338ccef33bfce
noncomputable def c28tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c28trl c28trr
noncomputable def c28t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c28tl c28tr
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c28t⟩
theorem c28tll_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tll.values = true := by
  decide +kernel
theorem c28tlr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tlr.values = true := by
  decide +kernel
theorem c28tl_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c28tll c28tlr (by decide +kernel) c28tll_closed c28tlr_closed
theorem c28trl_closed : every (GhostNGram.checkLocal c28M c28S 1) c28trl.values = true := by
  decide +kernel
theorem c28trr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28trr.values = true := by
  decide +kernel
theorem c28tr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c28trl c28trr (by decide +kernel) c28trl_closed c28trr_closed
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c28tl c28tr (by decide +kernel) c28tl_closed c28tr_closed
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 15365516777
noncomputable def c29tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf13337c3103c4cf1c0f0c3c00c3c3000f3c3c
noncomputable def c29tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33f0338cce03c8cf2f3cbcce
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c29t⟩
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tl.values = true := by
  decide +kernel
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tr.values = true := by
  decide +kernel
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 15365596777
noncomputable def c30t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff30fc0f203383ff33f7c3103c403c00c3c3030f3cfd
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c30t⟩
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  decide +kernel
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 134340777
noncomputable def c31t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3383c3f3f40fd33f40f230f7c3103c403c00c3c3030f3c3d
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c31t⟩
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  decide +kernel
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 14342244777
noncomputable def c32t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0ce0f0c0f100c003c30f00f2
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c32t⟩
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  decide +kernel
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 454340777
noncomputable def c33tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf130f3c310cc4ff000c3c3033c003c
noncomputable def c33tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f20338ffd33f7cfd0ff7ffd
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c33t⟩
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tl.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tr.values = true := by
  decide +kernel
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 774260777
noncomputable def c34tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3370f1003700d30f003100c0c3000f00f1
noncomputable def c34tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c3c80ce3337ccd03cb0ce
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c34t⟩
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tl.values = true := by
  decide +kernel
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tr.values = true := by
  decide +kernel
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 774268777
noncomputable def c35t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcf0cec0380ce0fcc0f23337ccd03c403000f0c3cc3c70f2
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c35t⟩
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  decide +kernel
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 774340777
noncomputable def c36t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3383f333f7cfd03cbc3103c403c00c3c3030f3c3d
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c36t⟩
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  decide +kernel
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 8518244777
noncomputable def c37tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fc0cf333c3cf303c00c033000f0c3c
noncomputable def c37tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3338fce0fccff203c40f233c80ce
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c37t⟩
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tl.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tr.values = true := by
  decide +kernel
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 21318244777
noncomputable def c38tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fc3ff30fc33f03fcc0f0c3c00c03f000f00fc
noncomputable def c38tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30ffccce0f38fce0fc8ff20fc40f233c80ce
noncomputable def c38t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c38tl c38tr
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c38t⟩
theorem c38tl_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tl.values = true := by
  decide +kernel
theorem c38tr_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tr.values = true := by
  decide +kernel
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c38tl c38tr (by decide +kernel) c38tl_closed c38tr_closed
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 22598244777
noncomputable def c39tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc03c4cfc0ff33fc30f00fc00c003cc0f30fc
noncomputable def c39tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3ce3f383f33fc80ce03c8cf20fc8cce
noncomputable def c39t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c39tl c39tr
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c39t⟩
theorem c39tl_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tl.values = true := by
  decide +kernel
theorem c39tr_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tr.values = true := by
  decide +kernel
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c39tl c39tr (by decide +kernel) c39tl_closed c39tr_closed
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 14982244777
noncomputable def c40tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffcfff03fc33f3cfccff3c3c03f303c00c003c30f30fc
noncomputable def c40tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff3f383f333fc0ce33383f203c8cf23fc83ce
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c40t⟩
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tl.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tr.values = true := by
  decide +kernel
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 1031068777
noncomputable def c41t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3303383ce000800d033400e03c4cfc00c40f000c0c3030f03f1
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c41t⟩
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  decide +kernel
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 2310436777
noncomputable def c42t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f03340ce0f380f10fc4c3c00c00f033f000d
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c42t⟩
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  decide +kernel
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 1159396777
noncomputable def c43t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f300cc3c203383330c340f10034c3c00c03303cf00c2
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c43t⟩
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  decide +kernel
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 775908777
noncomputable def c44t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce00ccccd000830e30c40f100c3c3030f000d
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c44t⟩
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  decide +kernel
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 8454476777
noncomputable def c45tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4c3c3cf3cf000c3c30fcc3ff0
noncomputable def c45tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c0ce00ccccd03c400d0c34fcd
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c45t⟩
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tl.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tr.values = true := by
  decide +kernel
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 838796777
noncomputable def c46tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc02c0340cdc3340f1c3c4c3c00c0c30c0c400d
noncomputable def c46tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fccfc330ccf33300cf033f3080cec338c33
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c46t⟩
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tl.values = true := by
  decide +kernel
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tr.values = true := by
  decide +kernel
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 1160556777
noncomputable def c47tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3031ccc4f3c33f0ffc33c0ff000c0c303cc0c3c
noncomputable def c47tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf340cdc3343cdc03430dc3c73f1003730d
noncomputable def c47tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c47tll c47tlr
noncomputable def c47trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333bf0e033b0ce303bc0ec3c8cf2f3c8f0e
noncomputable def c47trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf33c0ccc330f3b3ce00cfc33
noncomputable def c47tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c47trl c47trr
noncomputable def c47t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c47tl c47tr
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c47t⟩
theorem c47tll_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tll.values = true := by
  decide +kernel
theorem c47tlr_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tlr.values = true := by
  decide +kernel
theorem c47tl_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c47tll c47tlr (by decide +kernel) c47tll_closed c47tlr_closed
theorem c47trl_closed : every (GhostNGram.checkLocal c47M c47S 1) c47trl.values = true := by
  decide +kernel
theorem c47trr_closed : every (GhostNGram.checkLocal c47M c47S 1) c47trr.values = true := by
  decide +kernel
theorem c47tr_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c47trl c47trr (by decide +kernel) c47trl_closed c47trr_closed
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c47tl c47tr (by decide +kernel) c47tl_closed c47tr_closed
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 1031148777
noncomputable def c48t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333b033033b3fd300b0cec0f70f100f4c3c00c0cf003c43fd
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c48t⟩
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  decide +kernel
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 20487948777
noncomputable def c49tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3dcfc4ff1c3c703103c43f133f0cf030f00f000c0c30c3c3cfc
noncomputable def c49tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03fcf38cce0f38fce0338c0230383fd03f70fdcff70ce
noncomputable def c49t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c49tl c49tr
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c49t⟩
theorem c49tl_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tl.values = true := by
  decide +kernel
theorem c49tr_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tr.values = true := by
  decide +kernel
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c49tl c49tr (by decide +kernel) c49tl_closed c49tr_closed
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 392748777
noncomputable def c50t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0330c80ce03c403030f003d
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c50t⟩
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  decide +kernel
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 1032748777
noncomputable def c51tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40f1c3c4cfc00c0c3030f3031
noncomputable def c51tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3cecf380cec3f4c32303b0ce
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c51t⟩
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tl.values = true := by
  decide +kernel
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tr.values = true := by
  decide +kernel
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 7689548777
noncomputable def c52t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf3fc8f3233c80ce0cf40f100f4c3c00c03303cf0c32
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c52t⟩
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  decide +kernel
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 20489548777
noncomputable def c53tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc43f1cfc40f1fff3031c3c7cfc30f0cfccfc003030c03f03fc0ffc
noncomputable def c53tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff3f380ff0f3b0ce333b3ce303b3fd30cb0fdc0f40fd0ff40ce
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c53t⟩
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tl.values = true := by
  decide +kernel
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tr.values = true := by
  decide +kernel
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 391476777
noncomputable def c54t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0ccc3033833d0308c0303c433c3cf003c00c033030f003d
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c54t⟩
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  decide +kernel
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 391956777
noncomputable def c55t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0ccc3300c0c2033830300f4f3c03c4c3c00c003c0cf033d
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c55t⟩
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  decide +kernel
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 393556777
noncomputable def c56t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0ccc30f0cc0303c80ce3c0c03d3cf00f130f00300cc003c0cf033d
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c56t⟩
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  decide +kernel
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 8390516777
noncomputable def c57t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33f40ce30cc0f100c3c3030f003d
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c57t⟩
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  decide +kernel
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 8454516777
noncomputable def c58tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40f1c3c7c3c00c3c3030f3c31
noncomputable def c58tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcce30cf0ce33f7cfd0338cce
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c58t⟩
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tl.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tr.values = true := by
  decide +kernel
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 839476777
noncomputable def c59t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33f0080ce03c403030f003d
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c59t⟩
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  decide +kernel
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 1030996777
noncomputable def c60t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3c203380f100c0c3c03f003d
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c60t⟩
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  decide +kernel
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 1031476777
noncomputable def c61t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff33ccccf3033833d0f08c3303c40fc0ff0c3c00c03303cf003d
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c61t⟩
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  decide +kernel
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 1032596777
noncomputable def c62tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f70f100f70fc00c0c3c03f00f1
noncomputable def c62tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccccef3380cecfc8ff2ffcb0ce
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c62t⟩
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tl.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tr.values = true := by
  decide +kernel
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 8902516777
noncomputable def c63t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf33ccc333cccff30cf40f100f4c3c00c03303cf00ce
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c63t⟩
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  decide +kernel
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 72636777
noncomputable def c64tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf103f30fcc0c703c00c0c3000f0c3c
noncomputable def c64tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cb0f233cb0fd00f703d03f40f2
noncomputable def c64tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c64tll c64tlr
noncomputable def c64trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33380cec338c0ecfc8ff2ffcbc0e
noncomputable def c64trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0fcc3030f0c3330c3c3
noncomputable def c64tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c64trl c64trr
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c64t⟩
theorem c64tll_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tll.values = true := by
  decide +kernel
theorem c64tlr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tlr.values = true := by
  decide +kernel
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c64tll c64tlr (by decide +kernel) c64tll_closed c64tlr_closed
theorem c64trl_closed : every (GhostNGram.checkLocal c64M c64S 1) c64trl.values = true := by
  decide +kernel
theorem c64trr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64trr.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c64trl c64trr (by decide +kernel) c64trl_closed c64trr_closed
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 520476777
noncomputable def c65t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3330c0ce0cc830e3338cf100f7c3c00c0c3c03c703d
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c65t⟩
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  decide +kernel
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 520636777
noncomputable def c66tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f133f0ffc00c0c3030f3031
noncomputable def c66tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cb3323ccbf320ff73fdc0f40fdc3f4332
noncomputable def c66tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c66tll c66tlr
noncomputable def c66trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33bf0e033b0ce0c3b30e3fcbff2f038f0e
noncomputable def c66trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0c3c3cf0cfc3c30ccc3cf3bfce030fcc3
noncomputable def c66tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c66trl c66trr
noncomputable def c66t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c66tl c66tr
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c66t⟩
theorem c66tll_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tll.values = true := by
  decide +kernel
theorem c66tlr_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tlr.values = true := by
  decide +kernel
theorem c66tl_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c66tll c66tlr (by decide +kernel) c66tll_closed c66tlr_closed
theorem c66trl_closed : every (GhostNGram.checkLocal c66M c66S 1) c66trl.values = true := by
  decide +kernel
theorem c66trr_closed : every (GhostNGram.checkLocal c66M c66S 1) c66trr.values = true := by
  decide +kernel
theorem c66tr_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c66trl c66trr (by decide +kernel) c66trl_closed c66trr_closed
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c66tl c66tr (by decide +kernel) c66tl_closed c66tr_closed
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 838556777
noncomputable def c67tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303bc0ec0f40fdc3f40f1c3c4c3c00c0c30c0c403d
noncomputable def c67tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfcf30fcf3f303cf0f3c338ccef338cf3
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c67t⟩
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tl.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tr.values = true := by
  decide +kernel
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 1160636777
noncomputable def c68tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03f70fd0ff403d00c0c3c03c703d
noncomputable def c68tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fccfce0338cce0f380f3
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c68t⟩
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tl.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tr.values = true := by
  decide +kernel
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 20489956777
noncomputable def c69t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3803f00380cd00080ce03c4cfc00c40f000c0c3030f03f1
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c69t⟩
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  decide +kernel
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 777996777
noncomputable def c70tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc3370f133c7cf1f0f003100c0c3030f00f1
noncomputable def c70tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf33c338cce003b00e033bcce
noncomputable def c70t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c70tl c70tr
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c70t⟩
theorem c70tl_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tl.values = true := by
  decide +kernel
theorem c70tr_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tr.values = true := by
  decide +kernel
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c70tl c70tr (by decide +kernel) c70tl_closed c70tr_closed
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 841996777
noncomputable def c71tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd000b0f1c0340cd00c703100c0c3030f00f1
noncomputable def c71tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fccfc330ccf333033b0ce330bcc20038c33
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c71t⟩
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tl.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tr.values = true := by
  decide +kernel
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 20490036777
noncomputable def c72t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x338c3f00083c2003803103c4c3c00c0c3003f00fd
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c72t⟩
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  decide +kernel
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 842076777
noncomputable def c73tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3c40fdc3f403100c0c3030f00f1
noncomputable def c73tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fccccec0380cec33bcce
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c73t⟩
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tl.values = true := by
  decide +kernel
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tr.values = true := by
  decide +kernel
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 138308777
noncomputable def c74t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030c00e000830203380f10034c3c00c0c3000c40cd
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c74t⟩
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  decide +kernel
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 138316777
noncomputable def c75t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c0c00200380ce00c40f100c0c3030f00cd
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c75t⟩
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  decide +kernel
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 138372777
noncomputable def c76t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303383ce00083f103f400e00c4cfc3ff03f000c0c3030f00f1
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c76t⟩
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  decide +kernel
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 138380777
noncomputable def c77t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce000c00e03f4002033803103c4c3c00c0c3033f03f1
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c77t⟩
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  decide +kernel
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 458372777
noncomputable def c78t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303383ce00083f103f400e00c4cfc3ff03f000c0c3030f00f1
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c78t⟩
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  decide +kernel
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 458380777
noncomputable def c79t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce000c00e03f4002033803103c4c3c00c0c3033f03f1
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c79t⟩
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  decide +kernel
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 714308777
noncomputable def c80t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc30200380ce03c40cd00c0c3030f0002
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c80t⟩
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  decide +kernel
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 714372777
noncomputable def c81t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3803300380fd00080ce03c4cfc3ff03f000c0c3030f03f1
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c81t⟩
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  decide +kernel
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 714380777
noncomputable def c82t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf38033000800e03380f10fc4c3c00c0c3033f00fd
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c82t⟩
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  decide +kernel
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 714396777
noncomputable def c83t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc3f300380ce0f380f103f4c3c00c0c3033f0002
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c83t⟩
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  decide +kernel
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 778380777
noncomputable def c84t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3303383ce0008cfd0ff400e03c4ffc30c4c3c00c3c3033f03f1
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c84t⟩
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  decide +kernel
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 778388777
noncomputable def c85t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce00cc00200380ce30c40f100c3c3030f0cfd
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c85t⟩
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  decide +kernel
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 1034244777
noncomputable def c86t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce00cc00200380ce33f00f100c00f030f03f1
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c86t⟩
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  decide +kernel
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 778796777
noncomputable def c87tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf103340f1c3c4cf1f0f003100c0c3030f3031
noncomputable def c87tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fccfcce0ccf333033b0ce000800ec038cce
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c87t⟩
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tl.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tr.values = true := by
  decide +kernel
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 842876777
noncomputable def c88tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xb0f103f70fd00c703100c0c3030f00f1
noncomputable def c88tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fccccec0380cec33bcce
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c88t⟩
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tl.values = true := by
  decide +kernel
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tr.values = true := by
  decide +kernel
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 779108777
noncomputable def c89tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x2030b0f133c4ccdf0f0c3100c3c3030f00f1
noncomputable def c89tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccc033c0cc333033b0cec03830ecc38cce
noncomputable def c89t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c89tl c89tr
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c89t⟩
theorem c89tl_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tl.values = true := by
  decide +kernel
theorem c89tr_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tr.values = true := by
  decide +kernel
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c89tl c89tr (by decide +kernel) c89tl_closed c89tr_closed
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 779172777
noncomputable def c90tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xed3b9000737fced21600073ff400139000737fc4d3b9000737fc000050000058c0001400073ff40000000000180053b90000018085bb9000001804d21600073ff4
noncomputable def c90tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x4d2160000060ea769d00e7fce9a42cc000003020029000000302a42dd000039e50000900e7fce90029d00000c99a42dd00000c990029d000039e50269d00e7fce9
noncomputable def c90tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 12929) c90tll c90tlr
noncomputable def c90trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xa769000e7fd5aa769000003b4e0000000e7fd520269000e7fd5a4d3b40007383eed3b40007383e000000000ba16000140000082e001340007383e0269000003b4e
noncomputable def c90trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xed3b41cffaec30001400006ec3001341cffaec34d3b41cffaec34d21600006eb30269d00e6fa66a769d00e6fa66000001cffa483ed21600006eb3
noncomputable def c90tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 38669843046) c90trl c90trr
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 4171641605064206) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 4 5 0xe7f000730000300000), (unpackWindows 14 4 5 0xa42dda769d0269d0029ded2164d216ed3b44d3b40013400014a7690026900000900000), c90t⟩
theorem c90tll_closed : every (GhostNGram.checkLocal c90M c90S 3) c90tll.values = true := by
  decide +kernel
theorem c90tlr_closed : every (GhostNGram.checkLocal c90M c90S 3) c90tlr.values = true := by
  decide +kernel
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 3) c90tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 12929) c90tll c90tlr (by decide +kernel) c90tll_closed c90tlr_closed
theorem c90trl_closed : every (GhostNGram.checkLocal c90M c90S 3) c90trl.values = true := by
  decide +kernel
theorem c90trr_closed : every (GhostNGram.checkLocal c90M c90S 3) c90trr.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 3) c90tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 38669843046) c90trl c90trr (by decide +kernel) c90trl_closed c90trr_closed
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 3) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4171641605064206) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 779188777
noncomputable def c91t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce00cc00200380ce30c40f100c3c3030f0cfd
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c91t⟩
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  decide +kernel
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 779436777
noncomputable def c92tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc334cf1f3c40cdf0f00f100c0c3030f30f1
noncomputable def c92tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf33c338cce003b00e033bcce
noncomputable def c92t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c92tl c92tr
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c92t⟩
theorem c92tl_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tl.values = true := by
  decide +kernel
theorem c92tr_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tr.values = true := by
  decide +kernel
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c92tl c92tr (by decide +kernel) c92tl_closed c92tr_closed
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 843436777
noncomputable def c93tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c80cdc334032f0f00f100c0c3030f30f1
noncomputable def c93tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf33c338cce003b00e033bcce
noncomputable def c93t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c93tl c93tr
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c93t⟩
theorem c93tl_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tl.values = true := by
  decide +kernel
theorem c93tr_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tr.values = true := by
  decide +kernel
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c93tl c93tr (by decide +kernel) c93tl_closed c93tr_closed
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 843516777
noncomputable def c94tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xe03f70fd00c80f100c0c3030f30f1
noncomputable def c94tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcce033b0ce33383f3
noncomputable def c94t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c94tl c94tr
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c94t⟩
theorem c94tl_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tl.values = true := by
  decide +kernel
theorem c94tr_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tr.values = true := by
  decide +kernel
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c94tl c94tr (by decide +kernel) c94tl_closed c94tr_closed
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 20491556777
noncomputable def c95tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f0ffc30c43f000c3c3033c0c3c
noncomputable def c95tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0f3b03f03fc00e33343cd00c80ce
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c95t⟩
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tl.values = true := by
  decide +kernel
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tr.values = true := by
  decide +kernel
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 1291596777
noncomputable def c96t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3830f0038ccd00c80ce03c4cfc30c40f000c3c3030f03f1
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c96t⟩
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  decide +kernel
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 2571596777
noncomputable def c97t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c03200380ce30c40f100c3c3030f0ccd
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c97t⟩
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  decide +kernel
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 3851596777
noncomputable def c98t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0c3c00e00c80f203380f13034c3c00c3c3030c4ccd
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c98t⟩
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  decide +kernel
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 7691596777
noncomputable def c99tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3c0fcf03f0c0f3303fcc00c30c30c0c030000c300303c0c0cc30
noncomputable def c99tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fc3f3f0fc3c3ccf0ff3c3c0f03c3c3ffc0303ccc0f33c3c
noncomputable def c99tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c99tlll c99tllr
noncomputable def c99tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf10cfc700f1303c430f10ccc43f313fff030310f0c400f1
noncomputable def c99tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30032030c833cd0ff3400320fc3430cd0c0343c0d0cc343ccd
noncomputable def c99tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c99tlrl c99tlrr
noncomputable def c99tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62460) c99tll c99tlr
noncomputable def c99trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcb0ff2c33c803f2c0fc800f2c03c80f3200ccb0332c3cc80cf2
noncomputable def c99trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f0e33c3b030e30c380f0ec3038cc0ec0038c00e03038030e
noncomputable def c99trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c99trll c99trlr
noncomputable def c99trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3ce0cf383cce00f3b03ce0333b0ccec0338c0ce0c338ccce
noncomputable def c99trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fc3c3f0c0f00c3f030f0003f000fc3f38cfce0ff380c0f
noncomputable def c99trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c99trrl c99trrr
noncomputable def c99tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c99trl c99trr
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199730) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xccc00), c99t⟩
theorem c99tlll_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tlll.values = true := by
  decide +kernel
theorem c99tllr_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tllr.values = true := by
  decide +kernel
theorem c99tll_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c99tlll c99tllr (by decide +kernel) c99tlll_closed c99tllr_closed
theorem c99tlrl_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tlrl.values = true := by
  decide +kernel
theorem c99tlrr_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tlrr.values = true := by
  decide +kernel
theorem c99tlr_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c99tlrl c99tlrr (by decide +kernel) c99tlrl_closed c99tlrr_closed
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62460) c99tll c99tlr (by decide +kernel) c99tll_closed c99tlr_closed
theorem c99trll_closed : every (GhostNGram.checkLocal c99M c99S 2) c99trll.values = true := by
  decide +kernel
theorem c99trlr_closed : every (GhostNGram.checkLocal c99M c99S 2) c99trlr.values = true := by
  decide +kernel
theorem c99trl_closed : every (GhostNGram.checkLocal c99M c99S 2) c99trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c99trll c99trlr (by decide +kernel) c99trll_closed c99trlr_closed
theorem c99trrl_closed : every (GhostNGram.checkLocal c99M c99S 2) c99trrl.values = true := by
  decide +kernel
theorem c99trrr_closed : every (GhostNGram.checkLocal c99M c99S 2) c99trrr.values = true := by
  decide +kernel
theorem c99trr_closed : every (GhostNGram.checkLocal c99M c99S 2) c99trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c99trrl c99trrr (by decide +kernel) c99trrl_closed c99trrr_closed
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c99trl c99trr (by decide +kernel) c99trl_closed c99trr_closed
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 2) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199730) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 10251596777
noncomputable def c100tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc31f0c7cfc3cf3f3cfff3ff030f3f3000c3c30f3c3c3c
noncomputable def c100tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff340323337ccd3f34ff130370f1fcc40f133c4f0d
noncomputable def c100tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c100tll c100tlr
noncomputable def c100trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330e033bc0ec038c0e0c380f20fc833230cbc32ccc800e
noncomputable def c100trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0fc03c30fcc3cfceff383ce333bccecf3800f
noncomputable def c100tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c100trl c100trr
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c100t⟩
theorem c100tll_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tll.values = true := by
  decide +kernel
theorem c100tlr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tlr.values = true := by
  decide +kernel
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c100tll c100tlr (by decide +kernel) c100tll_closed c100tlr_closed
theorem c100trl_closed : every (GhostNGram.checkLocal c100M c100S 1) c100trl.values = true := by
  decide +kernel
theorem c100trr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100trr.values = true := by
  decide +kernel
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c100trl c100trr (by decide +kernel) c100trl_closed c100trr_closed
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 15371596777
noncomputable def c101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40f1c3c7c3c00c3c3030f0c31
noncomputable def c101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfccce0cfc0ce00c800ec03b0ce
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c101t⟩
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tl.values = true := by
  decide +kernel
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tr.values = true := by
  decide +kernel
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 16651596777
noncomputable def c102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcbc0d3337ccd30c7c3100c3c3030f00f1
noncomputable def c102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc0ce33cbcf20038c3f
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c102t⟩
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tl.values = true := by
  decide +kernel
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tr.values = true := by
  decide +kernel
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 20491596777
noncomputable def c103tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33c0ccf0303c0f0f0033c0ff30003c0fc30000c0f0303ccc300f0
noncomputable def c103tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3f03cfc3fcf030fccc3f03c3c3f0f0303c3cfc0fff03c0f0f33c
noncomputable def c103tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64752) c103tlll c103tllr
noncomputable def c103tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c403f1003c700f10c3c43c310ccc4fffc3f3f0f3fc0c0c43f31
noncomputable def c103tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3400320c3343ccd0cf343c0d0cc343ff130fc433f10c0343f0d
noncomputable def c103tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197617) c103tlrl c103tlrr
noncomputable def c103tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212220) c103tll c103tlr
noncomputable def c103trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcb03f2c03c80cf2c33c80f32c3cc80332030cb0c32c0cc800f2
noncomputable def c103trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3b0f0e00c3b030e30c380c0ec303b000ec3fc8000e30038cc0e
noncomputable def c103trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c103trll c103trlr
noncomputable def c103trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3833ce0f33803cec0f380ccec3338c0ce0033b00ce0c338ccce
noncomputable def c103trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fc3cff0c3f00cff033f000ff003fc3f38cfce0ff380c3f
noncomputable def c103trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c103trrl c103trrr
noncomputable def c103tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53006) c103trl c103trr
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xccc00), c103t⟩
theorem c103tlll_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tlll.values = true := by
  decide +kernel
theorem c103tllr_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tllr.values = true := by
  decide +kernel
theorem c103tll_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64752) c103tlll c103tllr (by decide +kernel) c103tlll_closed c103tllr_closed
theorem c103tlrl_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tlrl.values = true := by
  decide +kernel
theorem c103tlrr_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tlrr.values = true := by
  decide +kernel
theorem c103tlr_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197617) c103tlrl c103tlrr (by decide +kernel) c103tlrl_closed c103tlrr_closed
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212220) c103tll c103tlr (by decide +kernel) c103tll_closed c103tlr_closed
theorem c103trll_closed : every (GhostNGram.checkLocal c103M c103S 2) c103trll.values = true := by
  decide +kernel
theorem c103trlr_closed : every (GhostNGram.checkLocal c103M c103S 2) c103trlr.values = true := by
  decide +kernel
theorem c103trl_closed : every (GhostNGram.checkLocal c103M c103S 2) c103trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c103trll c103trlr (by decide +kernel) c103trll_closed c103trlr_closed
theorem c103trrl_closed : every (GhostNGram.checkLocal c103M c103S 2) c103trrl.values = true := by
  decide +kernel
theorem c103trrr_closed : every (GhostNGram.checkLocal c103M c103S 2) c103trrr.values = true := by
  decide +kernel
theorem c103trr_closed : every (GhostNGram.checkLocal c103M c103S 2) c103trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c103trrl c103trrr (by decide +kernel) c103trrl_closed c103trrr_closed
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53006) c103trl c103trr (by decide +kernel) c103trl_closed c103trr_closed
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 2) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 21771596777
noncomputable def c104tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c104tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d33c4ff130340f1fff0c313cc70f1
noncomputable def c104tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c104tll c104tlr
noncomputable def c104trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330e003b00e0c380f23f340320cc83f2
noncomputable def c104trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f00ff03f0cff3cec338cce0f38fce
noncomputable def c104tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c104trl c104trr
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c104t⟩
theorem c104tll_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tll.values = true := by
  decide +kernel
theorem c104tlr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tlr.values = true := by
  decide +kernel
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c104tll c104tlr (by decide +kernel) c104tll_closed c104tlr_closed
theorem c104trl_closed : every (GhostNGram.checkLocal c104M c104S 1) c104trl.values = true := by
  decide +kernel
theorem c104trr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104trr.values = true := by
  decide +kernel
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c104trl c104trr (by decide +kernel) c104trl_closed c104trr_closed
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 23051596777
noncomputable def c105tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcfff3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c105tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337c0d3c37f0d33c4ff13cc40f1c3c4c0d
noncomputable def c105tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c105tll c105tlr
noncomputable def c105trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3800ec03830ec3c8cf200c833203c83f2
noncomputable def c105trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccff03f30fc33fcf38fcec338cce0f3803f
noncomputable def c105tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c105trl c105trr
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c105t⟩
theorem c105tll_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tll.values = true := by
  decide +kernel
theorem c105tlr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tlr.values = true := by
  decide +kernel
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c105tll c105tlr (by decide +kernel) c105tll_closed c105tlr_closed
theorem c105trl_closed : every (GhostNGram.checkLocal c105M c105S 1) c105trl.values = true := by
  decide +kernel
theorem c105trr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105trr.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c105trl c105trr (by decide +kernel) c105trl_closed c105trr_closed
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 7691636777
noncomputable def c106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c03200380ce30c40f100c3c3030f0cfd
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c106t⟩
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  decide +kernel
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 20491636777
noncomputable def c107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3bc3f00c800e0338c3103c4c3c00c3c3033f0cfd
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c107t⟩
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  decide +kernel
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 1291676777
noncomputable def c108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3383cf00c83f20038c3103c4c3c00c3c3003f0cfd
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c108t⟩
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  decide +kernel
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 3851676777
noncomputable def c109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c03200380ce30c40f100c3c3030f0cfd
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c109t⟩
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  decide +kernel
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 7691676777
noncomputable def c110t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3c00ce03338000e000c803f203c380cf10c0c400f10c0f000303c0c00f300fcf030fd
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 2 3 2 0xc0), c110t⟩
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 2) c110t.values = true := by
  decide +kernel
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 10251676777
noncomputable def c111tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c4c3103c70f1f0f3cfc00c3c3030f3ffc
noncomputable def c111tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3203c8332ccc8f32f3f4ffdffc4c3d33f4032
noncomputable def c111tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c111tll c111tlr
noncomputable def c111trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ce3338f0efc380cec03830e0fcb3f2003b30e
noncomputable def c111trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfff380cf0f3b3ce3f3b0cf
noncomputable def c111tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c111trl c111trr
noncomputable def c111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c111tl c111tr
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c111t⟩
theorem c111tll_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tll.values = true := by
  decide +kernel
theorem c111tlr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tlr.values = true := by
  decide +kernel
theorem c111tl_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c111tll c111tlr (by decide +kernel) c111tll_closed c111tlr_closed
theorem c111trl_closed : every (GhostNGram.checkLocal c111M c111S 1) c111trl.values = true := by
  decide +kernel
theorem c111trr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111trr.values = true := by
  decide +kernel
theorem c111tr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c111trl c111trr (by decide +kernel) c111trl_closed c111trr_closed
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c111tl c111tr (by decide +kernel) c111tl_closed c111tr_closed
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 14091676777
noncomputable def c112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf383ff00c800e0338c3103c4c3c00c3c3033f0cfd
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c112t⟩
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  decide +kernel
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 15371676777
noncomputable def c113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03200380ce30c40f100c3c3030f0cfd
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c113t⟩
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  decide +kernel
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 16651676777
noncomputable def c114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ff33383ff033800ec03b0ce33f40f1c3c4c3c00c3c3030c4032
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c114t⟩
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  decide +kernel
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 20491676777
noncomputable def c115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff03383ce00c83f133f400e30c4cfc3ff03f000c3c3030f00f1
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c115t⟩
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  decide +kernel
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 21771676777
noncomputable def c116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf383ff0038cfd00c80ce03c4ffc30c4c3c00c3c3033f03f1
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c116t⟩
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  decide +kernel
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 23051676777
noncomputable def c117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3383ff00c83f200380f133f4c3c00c3c3030c4ffd
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c117t⟩
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  decide +kernel
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 139908777
noncomputable def c118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3230cb00d03370cdc0c40f100c0c3030f30f1
noncomputable def c118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30f0ce300fc03fcc800e0ccb3323cc80ce
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c118t⟩
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tl.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tr.values = true := by
  decide +kernel
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 139916777
noncomputable def c119t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0c303cc0f0ce00380ce300f0cdc3c40cdc0c403030c0c3c03c4032
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c119t⟩
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  decide +kernel
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 139972777
noncomputable def c120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c43f1c0c4ffcfff00f133f0ff030f03f000c0c30cfc3cfc
noncomputable def c120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce300c3ce033b0cecf3b3fd00cb0fd3fc40fd0ff400e
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c120t⟩
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tl.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tr.values = true := by
  decide +kernel
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 139980777
noncomputable def c121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f133f3cfc00c0c3030f3031
noncomputable def c121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c3cecf38fce00380ce03f70fd00cb0ce
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c121t⟩
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tl.values = true := by
  decide +kernel
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tr.values = true := by
  decide +kernel
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 139996777
noncomputable def c122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0f0ce00380ce300f0fdc3c40fdc0c403030c0c3c03c4032
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c122t⟩
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  decide +kernel
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 459972777
noncomputable def c123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf38c0300c800e03380f10fc4c3c00c00f033f003d
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c123t⟩
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  decide +kernel
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 715980777
noncomputable def c124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf38c3300383fd00c80ce0fc4ffc03c4c3c00c3c3033f0cfd
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c124t⟩
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  decide +kernel
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 715988777
noncomputable def c125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc00e03383ce03c4cfd00c3c3030f0032
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c125t⟩
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  decide +kernel
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 779972777
noncomputable def c126t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfce0c0cc00ce000c8000e00f38f031003c4303c000c3f0300cff0f0fd
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c126t⟩
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 2) c126t.values = true := by
  decide +kernel
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 779980777
noncomputable def c127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f10fc4cfc00c3c3030f0ffc
noncomputable def c127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0ce0f380320ff4ffdfff400e
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c127t⟩
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tl.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tr.values = true := by
  decide +kernel
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 779988777
noncomputable def c128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70f133f7c3100c3c3030f00f1
noncomputable def c128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccfceff383ce00380cec33b3ce
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c128t⟩
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tl.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tr.values = true := by
  decide +kernel
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 6155844777
noncomputable def c129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x323fc7ff10fc40f1c3c73f133f00fcc3f30f000c00f030f3cfc
noncomputable def c129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc03cccf00ccfceff38c330f380cec33bff2cfc8ff2003b3ce
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c129t⟩
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tl.values = true := by
  decide +kernel
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tr.values = true := by
  decide +kernel
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 15115844777
noncomputable def c130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcb0f100c83f203f30fc00c0c3cf0f00f1
noncomputable def c130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffcce30cccff033b0ceffc800ec038cce
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c130t⟩
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tl.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tr.values = true := by
  decide +kernel
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 1099972777
noncomputable def c131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce30cc00e03f40320338ffc03c4c3c00c03f033f03f1
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c131t⟩
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  decide +kernel
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 1099980777
noncomputable def c132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce30cc03200380ce03c43f100c0c3c33f00fd
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c132t⟩
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  decide +kernel
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 1099996777
noncomputable def c133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc330fcc0ce00c800e0f380f10fc4cfc00c0c3c3ff00fd
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c133t⟩
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  decide +kernel
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 22987844777
noncomputable def c134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3303fc00e03383ce03c43f100c0c3c33f0032
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c134t⟩
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  decide +kernel
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 460748777
noncomputable def c135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f10ff4f31fcc40f130f033100c0cf0f3c3331
noncomputable def c135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3c30f0ce333bcce003b00e3ff7ffd00c80ce
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c135t⟩
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tl.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tr.values = true := by
  decide +kernel
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 2574788777
noncomputable def c136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3370f133c7cf1f0f003100c0c3030f00f1
noncomputable def c136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cccef33800ffcc80ce0ccb3323ccb0ce
noncomputable def c136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c136tl c136tr
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c136t⟩
theorem c136tl_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tl.values = true := by
  decide +kernel
theorem c136tr_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tr.values = true := by
  decide +kernel
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c136tl c136tr (by decide +kernel) c136tl_closed c136tr_closed
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 3596908777
noncomputable def c137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f4c3c00c0c3033c0031
noncomputable def c137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03f033003f0cecff4c0e0338cce
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c137t⟩
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tl.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tr.values = true := by
  decide +kernel
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 3788908777
noncomputable def c138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3cf033b03333cc0f103f4c3c00c0c3000c4c0e
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c138t⟩
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  decide +kernel
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 2573428777
noncomputable def c139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03f43c2033803100c0c3030f00f1
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c139t⟩
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  decide +kernel
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 2575028777
noncomputable def c140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3c40fdc3f403100c0c3030f00f1
noncomputable def c140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fcce003f0ce3fcbff20338cce
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c140t⟩
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tl.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tr.values = true := by
  decide +kernel
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 2764956777
noncomputable def c141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03f40ce0f0c03100c0c3030f00f1
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c141t⟩
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  decide +kernel
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 3404956777
noncomputable def c142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcec3c40fdc3f403100c0c3030f00f1
noncomputable def c142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fff3003f3f3333bcce0fccff3
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c142t⟩
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tl.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tr.values = true := by
  decide +kernel
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 3853172777
noncomputable def c143t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3c0cce0003c00c2003340002003380cf1000c400f10c0f000300c0c003300ccf0000d
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c143t⟩
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 2) c143t.values = true := by
  decide +kernel
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 3853188777
noncomputable def c144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0020c080ce00c40f100c0c3030f00cd
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c144t⟩
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  decide +kernel
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 3853252777
noncomputable def c145t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c03cf0033800fd000080fce003c433fc000c403f0000c030300c0f00ff1
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c145t⟩
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 2) c145t.values = true := by
  decide +kernel
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 3853972777
noncomputable def c146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4c3c3cf00313cc0cf000c0c300cc0ff0
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f0f080ce003c30203343cd00080c2
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c146t⟩
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tl.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 3854052777
noncomputable def c147t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c03cf0033800fd000080fce003c433fc000c403f0000c030300c0f00ff1
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c147t⟩
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 2) c147t.values = true := by
  decide +kernel
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 3854612777
noncomputable def c148t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c030f003380032003c80cce033c4333c003c40330000c030300c0f000cd
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c148t⟩
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 2) c148t.values = true := by
  decide +kernel
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 3854692777
noncomputable def c149t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00f3c00ce003f4003203f3833fc003c403f0000c030300c0f00ff1
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c149t⟩
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 2) c149t.values = true := by
  decide +kernel
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 3854772777
noncomputable def c150tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x830e000dc540080dca9dc830e0000a0400000032810000a52a670106006e99c000000006018728000180000a0001230000394a9d4
noncomputable def c150tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x80000627000000260580080dd3bb20000e54eb081060000382000ee52953400a8dca54d042e01b95340002953382
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 982820173) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x370dca7294a5280018000), (unpackWindows 4 3 5 0x2008320c38000), c150t⟩
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tl.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tr.values = true := by
  decide +kernel
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 2) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 982820173) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 3854796777
noncomputable def c151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c30f00c80f203380f13034c3c00c3c3030c4ccd
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c151t⟩
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  decide +kernel
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 3854852777
noncomputable def c152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33800f3ff40320fc8c3103c4c3c00c3c300ff0cfd
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c152t⟩
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  decide +kernel
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 3854860777
noncomputable def c153t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c03cf0033803fd000c80fce03fc43031003c4303c000c0f0300cff030fd
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c153t⟩
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 2) c153t.values = true := by
  decide +kernel
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 3854876777
noncomputable def c154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c032033800f30c40f100c3c3030f0cfd
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c154t⟩
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  decide +kernel
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 4879044777
noncomputable def c155tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f30fc33f0c3c00c00f0c3c00fc
noncomputable def c155tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc80320fc8ff1c3c43f1cfc7ff1
noncomputable def c155tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c155tll c155tlr
noncomputable def c155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f0cf333c00f00ccc33033cfce0f3b3ce033bff2003b00ec33bfce
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c155t⟩
theorem c155tll_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tll.values = true := by
  decide +kernel
theorem c155tlr_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tlr.values = true := by
  decide +kernel
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c155tll c155tlr (by decide +kernel) c155tll_closed c155tlr_closed
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tr.values = true := by
  decide +kernel
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 4687364777
noncomputable def c156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f133f0ffc03c4c3c00c00f00fc00fc
noncomputable def c156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf00cc00f033c0ce30c83f200383ce
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c156t⟩
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tl.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tr.values = true := by
  decide +kernel
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 4751364777
noncomputable def c157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff0cc00f00cc0ce0f38c3300c80f10fc4c3c00c00f033f000e
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c157t⟩
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  decide +kernel
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 5900868777
noncomputable def c158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3003c0ce003830e00cc0f13034c3c00c3c3030c4ccd
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c158t⟩
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  decide +kernel
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 5900948777
noncomputable def c159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c0ce0f3803330c40f100c3c3030f0cfd
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c159t⟩
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  decide +kernel
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 5965764777
noncomputable def c160tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x330830c2cc30b3002033c4300200308333c00cf0c33c300f0003000cc0003c0c0f000f1
noncomputable def c160tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f333cc000f303ccc033003cc0cf30333b330e0033b300ecf308300e0cc380033
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c160t⟩
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tl.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tr.values = true := by
  decide +kernel
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 2) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 5967364777
noncomputable def c161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c3ce0fc80ce00cc3f13ff00f103f00300fc0c3c33f0c32
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c161t⟩
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  decide +kernel
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 9548908777
noncomputable def c162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03003cc0e033b00300c40f100c0c3030f00fd
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c162t⟩
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  decide +kernel
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 8973428777
noncomputable def c163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03f43c2033803100c0c3030f00f1
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c163t⟩
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  decide +kernel
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 8975028777
noncomputable def c164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c40fd0cc403130c4f31ffc3cf03fc3c3000c0c3033c0c3c
noncomputable def c164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c0cf003f00fc33ccce0f383f20ff4ffd0338fce
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c164t⟩
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tl.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tr.values = true := by
  decide +kernel
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 9164956777
noncomputable def c165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03f40ce0f0c03100c0c3030f00f1
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c165t⟩
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  decide +kernel
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 9804956777
noncomputable def c166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3103c4c3130f00310cc7cf03fc3c3000c0c3033c3ff0
noncomputable def c166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf003f00fc33ccce3f38ffd33f43fd03383f3
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c166t⟩
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tl.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tr.values = true := by
  decide +kernel
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 10254796777
noncomputable def c167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c0ce003cfcd03c4ccd00c8c3130f0f3cf3c0030f0c3f30ffc0f31
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c167t⟩
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  decide +kernel
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 12300868777
noncomputable def c168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3003c0ce003830e00cc0f13034c3c00c3c3030c4ccd
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c168t⟩
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  decide +kernel
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 12300948777
noncomputable def c169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce3338cfd33c7cf1f3f4c31f0c4c3c00c3c30f0f00f1
noncomputable def c169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33c00f3ccff33c03cc33f0cffce0f38fce00cc333
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c169t⟩
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tl.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tr.values = true := by
  decide +kernel
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 14094788777
noncomputable def c170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc334cf1f3c40cdf0f00f100c0c3030f30f1
noncomputable def c170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f333bcce00fc0ceccc8f32fccb0ce
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c170t⟩
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tl.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tr.values = true := by
  decide +kernel
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 14093428777
noncomputable def c171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c203380f100c0c3030f00fd
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c171t⟩
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  decide +kernel
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 14095028777
noncomputable def c172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80fdc3f40f100c0c3030f30f1
noncomputable def c172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcce00ff0ce3fcbff20338cce
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c172t⟩
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tl.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tr.values = true := by
  decide +kernel
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 14284956777
noncomputable def c173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0ce0f0c0f100c0c3030f00fd
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c173t⟩
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  decide +kernel
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 14924956777
noncomputable def c174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3380fdc3f40f100c0c3030f30f1
noncomputable def c174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffff300ff3f3333bcce0fccff3
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c174t⟩
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tl.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tr.values = true := by
  decide +kernel
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 15374252777
noncomputable def c175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf130c40f1c3c4c3c00c3c30c0f3c3c
noncomputable def c175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccff03f0cfccce33080cec33803f
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c175t⟩
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tl.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tr.values = true := by
  decide +kernel
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 15375852777
noncomputable def c176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0ffcccd33c80ce30f0c3100c3c30c0f00f1
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c176t⟩
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  decide +kernel
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 16588828777
noncomputable def c177tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00ec03c430cd0cf343031000c0f0300c0f000f1
noncomputable def c177tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fff000ff003f03ffcc0f3c0338c0cec00cc33f3
noncomputable def c177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c177tl c177tr
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c177t⟩
theorem c177tl_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tl.values = true := by
  decide +kernel
theorem c177tr_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tr.values = true := by
  decide +kernel
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 2) c177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c177tl c177tr (by decide +kernel) c177tl_closed c177tr_closed
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 15374132777
noncomputable def c178tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf030310f0f0fff00c0f0033c3f3c0ff303c3c0fc30000c0f0303ccc0f3f0
noncomputable def c178tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0c3f033080c0200c0800ce0ff343ccd0cf3400f10ccc43f310c3340002
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c178t⟩
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tl.values = true := by
  decide +kernel
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tr.values = true := by
  decide +kernel
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 2) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 15628868777
noncomputable def c179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc30e03380c330c40f100c3c3030f0ccd
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c179t⟩
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  decide +kernel
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 15756868777
noncomputable def c180tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f3cf0ffc0c3c0cc333000c3030f0c3f30
noncomputable def c180tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30370f133c4ff130c4f31fcf3cfcfff00f1
noncomputable def c180tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c180tll c180tlr
noncomputable def c180trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f380cec338ccec03830e3334fcd003b30e
noncomputable def c180trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff0cff33fc3fc03f0c0c0c30f0f03f
noncomputable def c180tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c180trl c180trr
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c180t⟩
theorem c180tll_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tll.values = true := by
  decide +kernel
theorem c180tlr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tlr.values = true := by
  decide +kernel
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c180tll c180tlr (by decide +kernel) c180tll_closed c180tlr_closed
theorem c180trl_closed : every (GhostNGram.checkLocal c180M c180S 1) c180trl.values = true := by
  decide +kernel
theorem c180trr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180trr.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c180trl c180trr (by decide +kernel) c180trl_closed c180trr_closed
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part154
