import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part174
noncomputable def c0M : Machine 4 := unpackMachine4 2973469217
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003003c00e303800303c40cd00c0c3000c4c02
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 2973493217
noncomputable def c1tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3370cdc3c733103c4cf1c0c4f3000c433000c0c30ccc0331
noncomputable def c1tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0fcc3c00fcc0f0c3c03cf0efc38c0e3c08cc2f03b003
noncomputable def c1t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1tl c1tr
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1t⟩
theorem c1tl_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tl.values = true := by
  decide +kernel
theorem c1tr_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tr.values = true := by
  decide +kernel
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1tl c1tr (by decide +kernel) c1tl_closed c1tr_closed
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 2973509217
noncomputable def c2tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0203370cdc3c733103c4cf1c0c4f3000c433000c0c30ccc0331
noncomputable def c2tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330fc03cc0fc30f303030c00ffc3bc0e3c38cc2cc08f02303b003
noncomputable def c2t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c2tl c2tr
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c2t⟩
theorem c2tl_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tl.values = true := by
  decide +kernel
theorem c2tr_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tr.values = true := by
  decide +kernel
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c2tl c2tr (by decide +kernel) c2tl_closed c2tr_closed
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 2973517217
noncomputable def c3tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccd0c0080c31003c400cd0f0c03330000c03030030c00031
noncomputable def c3tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc3033030cccc33000ccc030cc08300e0f0380303
noncomputable def c3t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15362) c3tl c3tr
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c3t⟩
theorem c3tl_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tl.values = true := by
  decide +kernel
theorem c3tr_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tr.values = true := by
  decide +kernel
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 2) c3t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15362) c3tl c3tr (by decide +kernel) c3tl_closed c3tr_closed
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 2973573217
noncomputable def c4t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30f3f38c0e333b00303f40f10fc43f000c0c3000c4c02
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4t⟩
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  decide +kernel
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 2973589217
noncomputable def c5t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033cc0e03083c2c00c03d03f403100c0c3003c4c02
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5t⟩
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  decide +kernel
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 2973597217
noncomputable def c6tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x200455f740082f557ddbe2485e975400855fabb1be240021756f89697a5d50000fd0ca0410be97aae00000000ca0410b8008a980000000060000055fa180042e85eab800080000bb1
noncomputable def c6tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x217c010bd4b85f0bd2f52c00022afd4385f004564fe17c2f5593f0001aabf50e17300004030000003205c10ba2afc6a000a0001838002d5fa60e042faabf1a80003f4c817
noncomputable def c6t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 71806485250) c6tl c6tr
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x157eb4bd217a5eaa0457557a2af5e96042c0040000), (unpackWindows 4 3 5 0x85f0085c0080000), c6t⟩
theorem c6tl_closed : every (GhostNGram.checkLocal c6M c6S 2) c6tl.values = true := by
  decide +kernel
theorem c6tr_closed : every (GhostNGram.checkLocal c6M c6S 2) c6tr.values = true := by
  decide +kernel
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 2) c6t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 71806485250) c6tl c6tr (by decide +kernel) c6tl_closed c6tr_closed
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 3293493217
noncomputable def c7tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc73330000c70031c0cc0c330000c3303000cc03330
noncomputable def c7tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33343cf1cf3c4c0cd033c70cf130cc400f1c03c4ccf1
noncomputable def c7tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197425) c7tll c7tlr
noncomputable def c7trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc38300e0cc3b330ecc3083cc23333430020c30b3cc2
noncomputable def c7trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30f3303c3c0fcf03c0c0f0003f000f3003f0c0f
noncomputable def c7tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c7trl c7trr
noncomputable def c7t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199885) c7tl c7tr
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x330ccc00), c7t⟩
theorem c7tll_closed : every (GhostNGram.checkLocal c7M c7S 2) c7tll.values = true := by
  decide +kernel
theorem c7tlr_closed : every (GhostNGram.checkLocal c7M c7S 2) c7tlr.values = true := by
  decide +kernel
theorem c7tl_closed : every (GhostNGram.checkLocal c7M c7S 2) c7tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197425) c7tll c7tlr (by decide +kernel) c7tll_closed c7tlr_closed
theorem c7trl_closed : every (GhostNGram.checkLocal c7M c7S 2) c7trl.values = true := by
  decide +kernel
theorem c7trr_closed : every (GhostNGram.checkLocal c7M c7S 2) c7trr.values = true := by
  decide +kernel
theorem c7tr_closed : every (GhostNGram.checkLocal c7M c7S 2) c7tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c7trl c7trr (by decide +kernel) c7trl_closed c7trr_closed
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 2) c7t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199885) c7tl c7tr (by decide +kernel) c7tl_closed c7tr_closed
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 3293501217
noncomputable def c8tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cc7f3103c433100c0c3000c7331
noncomputable def c8tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03f033003fcc2c334c023308c0e
noncomputable def c8t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c8tl c8tr
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c8t⟩
theorem c8tl_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tl.values = true := by
  decide +kernel
theorem c8tr_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tr.values = true := by
  decide +kernel
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c8tl c8tr (by decide +kernel) c8tl_closed c8tr_closed
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 3293517217
noncomputable def c9tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd0f343f103c70f10334ff0ffc0cf000c0c30f3c0031
noncomputable def c9tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fcc3c00fccccf33c03cfcec0ccc0e3f34c023338333
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c9t⟩
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tl.values = true := by
  decide +kernel
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tr.values = true := by
  decide +kernel
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 3293573217
noncomputable def c10tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f73f1c3c43f13fc4ff000c43f000c0c30cfc00f1
noncomputable def c10tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330f3c3f00fc0cc00f0c3fcce3f38c0ecff4c02333bfce
noncomputable def c10t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c10tl c10tr
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c10t⟩
theorem c10tl_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tl.values = true := by
  decide +kernel
theorem c10tr_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tr.values = true := by
  decide +kernel
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c10tl c10tr (by decide +kernel) c10tl_closed c10tr_closed
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 3293581217
noncomputable def c11tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f73f13fc40fd03c70f100c0c3000c43f1
noncomputable def c11tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0fc03c30fcc3f0333038ccef33800f
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c11t⟩
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tl.values = true := by
  decide +kernel
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tr.values = true := by
  decide +kernel
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 3293589217
noncomputable def c12tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3080fdc3f4c0203c70f100c0c3000c403d
noncomputable def c12tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf003f00f033cc0e0f0b3c23f0b033
noncomputable def c12t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c12tl c12tr
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c12t⟩
theorem c12tl_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tl.values = true := by
  decide +kernel
theorem c12tr_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tr.values = true := by
  decide +kernel
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c12tl c12tr (by decide +kernel) c12tl_closed c12tr_closed
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 3613469217
noncomputable def c13tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f1cfc40f100c4331c3c43f0cfc30f000c00f033c0ff0
noncomputable def c13tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c23f080c20c08f02330b3cd00080cd003430d0f34c02
noncomputable def c13tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c13tll c13tlr
noncomputable def c13trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333cccc0333f3bfcec0ccccef338f0e303830e03383ce
noncomputable def c13trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf3c3c0cfc33f00f0c3f3f3c3cc3f3003f30f
noncomputable def c13tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c13trl c13trr
noncomputable def c13t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c13tl c13tr
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c13t⟩
theorem c13tll_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tll.values = true := by
  decide +kernel
theorem c13tlr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tlr.values = true := by
  decide +kernel
theorem c13tl_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c13tll c13tlr (by decide +kernel) c13tll_closed c13tlr_closed
theorem c13trl_closed : every (GhostNGram.checkLocal c13M c13S 1) c13trl.values = true := by
  decide +kernel
theorem c13trr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13trr.values = true := by
  decide +kernel
theorem c13tr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c13trl c13trr (by decide +kernel) c13trl_closed c13trr_closed
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c13tl c13tr (by decide +kernel) c13tl_closed c13tr_closed
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 3613493217
noncomputable def c14tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4ff000c7031ccc0f3000c30300cc0cf0
noncomputable def c14tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf340cdc3343cd0fc400d03c70f133c430d
noncomputable def c14tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c14tll c14tlr
noncomputable def c14trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cff0e3338fce303bc0e3c08cc23f08f0e
noncomputable def c14trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf0c3f30fc33f00fc3cf3f3003cc0f
noncomputable def c14tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c14trl c14trr
noncomputable def c14t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c14tl c14tr
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c14t⟩
theorem c14tll_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tll.values = true := by
  decide +kernel
theorem c14tlr_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tlr.values = true := by
  decide +kernel
theorem c14tl_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c14tll c14tlr (by decide +kernel) c14tll_closed c14tlr_closed
theorem c14trl_closed : every (GhostNGram.checkLocal c14M c14S 1) c14trl.values = true := by
  decide +kernel
theorem c14trr_closed : every (GhostNGram.checkLocal c14M c14S 1) c14trr.values = true := by
  decide +kernel
theorem c14tr_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c14trl c14trr (by decide +kernel) c14trl_closed c14trr_closed
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c14tl c14tr (by decide +kernel) c14tl_closed c14tr_closed
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 3613509217
noncomputable def c15tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30083f10f3403100c0cf00fc00f1
noncomputable def c15tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c3f3003f0333038cce3f380f3
noncomputable def c15t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c15tl c15tr
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c15t⟩
theorem c15tl_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tl.values = true := by
  decide +kernel
theorem c15tr_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tr.values = true := by
  decide +kernel
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c15tl c15tr (by decide +kernel) c15tl_closed c15tr_closed
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 3613517217
noncomputable def c16tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30031030c433f00ffc00031c33c0ccf0000c030f0033c03cf0
noncomputable def c16tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c4c0f1033c70cf1c3cc400f100cc7033103cc700f1
noncomputable def c16tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199729) c16tlll c16tllr
noncomputable def c16tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03370c0dc0c370f0d03fc70ff1c0fc4c3f10cfc7000d
noncomputable def c16tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf30833020fc0830c2c3f34300200f3703cd03f343c02
noncomputable def c16tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199885) c16tlrl c16tlrr
noncomputable def c16tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c16tll c16tlr
noncomputable def c16trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cecc33b330e0fc3b3f0e0f03b3c0e0ff08300ecc038330e
noncomputable def c16trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3ccccc3330ccc0f330cf383fce0f33b3cce3f338c033
noncomputable def c16trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c16trll c16trlr
noncomputable def c16trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3303cc00f0303f0c0f33fcc000f303ccccf330fcf000f
noncomputable def c16trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f3cc0cf3333cc3cf03c3f0f0fc0c3cc30f0cc3ccf0f
noncomputable def c16trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 783) c16trrl c16trrr
noncomputable def c16tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53043) c16trl c16trr
noncomputable def c16t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13250) c16tl c16tr
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xccc00), c16t⟩
theorem c16tlll_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tlll.values = true := by
  decide +kernel
theorem c16tllr_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tllr.values = true := by
  decide +kernel
theorem c16tll_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199729) c16tlll c16tllr (by decide +kernel) c16tlll_closed c16tllr_closed
theorem c16tlrl_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tlrl.values = true := by
  decide +kernel
theorem c16tlrr_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tlrr.values = true := by
  decide +kernel
theorem c16tlr_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199885) c16tlrl c16tlrr (by decide +kernel) c16tlrl_closed c16tlrr_closed
theorem c16tl_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c16tll c16tlr (by decide +kernel) c16tll_closed c16tlr_closed
theorem c16trll_closed : every (GhostNGram.checkLocal c16M c16S 2) c16trll.values = true := by
  decide +kernel
theorem c16trlr_closed : every (GhostNGram.checkLocal c16M c16S 2) c16trlr.values = true := by
  decide +kernel
theorem c16trl_closed : every (GhostNGram.checkLocal c16M c16S 2) c16trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c16trll c16trlr (by decide +kernel) c16trll_closed c16trlr_closed
theorem c16trrl_closed : every (GhostNGram.checkLocal c16M c16S 2) c16trrl.values = true := by
  decide +kernel
theorem c16trrr_closed : every (GhostNGram.checkLocal c16M c16S 2) c16trrr.values = true := by
  decide +kernel
theorem c16trr_closed : every (GhostNGram.checkLocal c16M c16S 2) c16trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 783) c16trrl c16trrr (by decide +kernel) c16trrl_closed c16trrr_closed
theorem c16tr_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53043) c16trl c16trr (by decide +kernel) c16trl_closed c16trr_closed
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 2) c16t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13250) c16tl c16tr (by decide +kernel) c16tl_closed c16tr_closed
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 3613573217
noncomputable def c17t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30f3f38c0e333b0330ff40f10fc43f000c0cf000c4c02
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c17t⟩
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  decide +kernel
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 3613589217
noncomputable def c18t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf003c0cf30380c20f0b0330ff403d03f403100c0cf003c4c02
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c18t⟩
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  decide +kernel
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 3613597217
noncomputable def c19t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f0fcc00f3f38c0e333b0330ff40f10fc43f000c0cf000c4c02
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c19t⟩
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  decide +kernel
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 3805493217
noncomputable def c20tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4331ccc40f1ccc003100c30300cc3031
noncomputable def c20tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc23008f0233080cd0fc400d0c343cd
noncomputable def c20tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c20tll c20tlr
noncomputable def c20trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3c0cf333c3ccccef038f0efc38fce
noncomputable def c20trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfcc3f0cf0f3cc0f3fcc00fc03c30f
noncomputable def c20tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c20trl c20trr
noncomputable def c20t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c20tl c20tr
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c20t⟩
theorem c20tll_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tll.values = true := by
  decide +kernel
theorem c20tlr_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tlr.values = true := by
  decide +kernel
theorem c20tl_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c20tll c20tlr (by decide +kernel) c20tll_closed c20tlr_closed
theorem c20trl_closed : every (GhostNGram.checkLocal c20M c20S 1) c20trl.values = true := by
  decide +kernel
theorem c20trr_closed : every (GhostNGram.checkLocal c20M c20S 1) c20trr.values = true := by
  decide +kernel
theorem c20tr_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c20trl c20trr (by decide +kernel) c20trl_closed c20trr_closed
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c20tl c20tr (by decide +kernel) c20tl_closed c20tr_closed
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 3805573217
noncomputable def c21t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f0c3f0333338fce33ccc0203f43fd03c40300fc00310fc4c0e
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c21t⟩
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  decide +kernel
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 3485765597
noncomputable def c22tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30080f1c3c403100c003cc0f3031
noncomputable def c22tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f00f303fcf303cf0f333cc00f
noncomputable def c22t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c22tl c22tr
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c22t⟩
theorem c22tl_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tl.values = true := by
  decide +kernel
theorem c22tr_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tr.values = true := by
  decide +kernel
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c22tl c22tr (by decide +kernel) c22tl_closed c22tr_closed
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 2590573577
noncomputable def c23t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0c3cc0e30c8cf2333803103c703c00c3c30f0f0ccd
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c23t⟩
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  decide +kernel
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 3806589217
noncomputable def c24tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3200340cd333403100c0c30f0c00f1
noncomputable def c24tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03cc3f3003c033003b00e3038c33
noncomputable def c24t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c24tl c24tr
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c24t⟩
theorem c24tl_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tl.values = true := by
  decide +kernel
theorem c24tr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tr.values = true := by
  decide +kernel
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c24tl c24tr (by decide +kernel) c24tl_closed c24tr_closed
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 2590613277
noncomputable def c25tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333030cc3c3300ccc00330000c330303c0c30330
noncomputable def c25tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc30c30cf0c30030c0c033300c3c033030c
noncomputable def c25tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62256) c25tlll c25tllr
noncomputable def c25tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03c7c331003c703313cc30003100cc4c331
noncomputable def c25tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0334fcf1303343cf1c33c4ccf1f33c73cf1
noncomputable def c25tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c25tlrl c25tlrr
noncomputable def c25tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c25tll c25tlr
noncomputable def c25trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0320f3373ccd300c8cccdcc3340ccdc3337cccd
noncomputable def c25trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33cb30f2033cbc0f2003cb00f2303c830f2
noncomputable def c25trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c25trll c25trlr
noncomputable def c25trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc3b330e3cc38300ef33c83cf2cf3c8330e
noncomputable def c25trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f03c3c0fcf03ccc0fc003c0c0fc303fcc0f
noncomputable def c25trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15) c25trrl c25trrr
noncomputable def c25tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c25trl c25trr
noncomputable def c25t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c25tl c25tr
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0xfcc3f0cc00), c25t⟩
theorem c25tlll_closed : every (GhostNGram.checkLocal c25M c25S 2) c25tlll.values = true := by
  decide +kernel
theorem c25tllr_closed : every (GhostNGram.checkLocal c25M c25S 2) c25tllr.values = true := by
  decide +kernel
theorem c25tll_closed : every (GhostNGram.checkLocal c25M c25S 2) c25tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62256) c25tlll c25tllr (by decide +kernel) c25tlll_closed c25tllr_closed
theorem c25tlrl_closed : every (GhostNGram.checkLocal c25M c25S 2) c25tlrl.values = true := by
  decide +kernel
theorem c25tlrr_closed : every (GhostNGram.checkLocal c25M c25S 2) c25tlrr.values = true := by
  decide +kernel
theorem c25tlr_closed : every (GhostNGram.checkLocal c25M c25S 2) c25tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c25tlrl c25tlrr (by decide +kernel) c25tlrl_closed c25tlrr_closed
theorem c25tl_closed : every (GhostNGram.checkLocal c25M c25S 2) c25tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c25tll c25tlr (by decide +kernel) c25tll_closed c25tlr_closed
theorem c25trll_closed : every (GhostNGram.checkLocal c25M c25S 2) c25trll.values = true := by
  decide +kernel
theorem c25trlr_closed : every (GhostNGram.checkLocal c25M c25S 2) c25trlr.values = true := by
  decide +kernel
theorem c25trl_closed : every (GhostNGram.checkLocal c25M c25S 2) c25trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c25trll c25trlr (by decide +kernel) c25trll_closed c25trlr_closed
theorem c25trrl_closed : every (GhostNGram.checkLocal c25M c25S 2) c25trrl.values = true := by
  decide +kernel
theorem c25trrr_closed : every (GhostNGram.checkLocal c25M c25S 2) c25trrr.values = true := by
  decide +kernel
theorem c25trr_closed : every (GhostNGram.checkLocal c25M c25S 2) c25trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15) c25trrl c25trrr (by decide +kernel) c25trrl_closed c25trrr_closed
theorem c25tr_closed : every (GhostNGram.checkLocal c25M c25S 2) c25tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c25trl c25trr (by decide +kernel) c25trl_closed c25trr_closed
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 2) c25t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c25tl c25tr (by decide +kernel) c25tl_closed c25tr_closed
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 2590613377
noncomputable def c26tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cccff3030cffc3c0cfc30f30fcc3c3000c0c300cc3cf0
noncomputable def c26tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0e003cff23cc8cf23038fcd00c80cd0cc40f13334c32
noncomputable def c26t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c26tl c26tr
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c26t⟩
theorem c26tl_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tl.values = true := by
  decide +kernel
theorem c26tr_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tr.values = true := by
  decide +kernel
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c26tl c26tr (by decide +kernel) c26tl_closed c26tr_closed
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 2590621217
noncomputable def c27tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30d000c40c31003c4f3f0000c0f0303c3c0fff0
noncomputable def c27tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3f320c03830320c33433cd0ff343332
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c27t⟩
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tl.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tr.values = true := by
  decide +kernel
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 2) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 2782629217
noncomputable def c28tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3340031003c433f0000c0f0300c3c03ff0
noncomputable def c28tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c030e0300c0f3203f34303200cc8300e
noncomputable def c28t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c28tl c28tr
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3300), (unpackWindows 2 3 2 0xc0), c28t⟩
theorem c28tl_closed : every (GhostNGram.checkLocal c28M c28S 2) c28tl.values = true := by
  decide +kernel
theorem c28tr_closed : every (GhostNGram.checkLocal c28M c28S 2) c28tr.values = true := by
  decide +kernel
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 2) c28t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c28tl c28tr (by decide +kernel) c28tl_closed c28tr_closed
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 2846629217
noncomputable def c29t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c000f00c380c0300c0c30cd0c0c80031000c0f030003c4300e
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c29t⟩
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 2) c29t.values = true := by
  decide +kernel
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 2974629217
noncomputable def c30tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf10c33400313cfc0fff0030c4ff303c3c0fc30000c0f0303ccc0fcf0
noncomputable def c30tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c000f0f038030e03c3833320fcc830320cf343fcd0f0c8300e
noncomputable def c30t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c30tl c30tr
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c30t⟩
theorem c30tl_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tl.values = true := by
  decide +kernel
theorem c30tr_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tr.values = true := by
  decide +kernel
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 2) c30t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c30tl c30tr (by decide +kernel) c30tl_closed c30tr_closed
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 3038629217
noncomputable def c31tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf10c33400313cfc0fff0030c4ff303c3c0fc30000c0f0303ccc0fcf0
noncomputable def c31tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c000f0f038030e03c3833320fcc830320cf343fcd0f0c8300e
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c31t⟩
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tl.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tr.values = true := by
  decide +kernel
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 2) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 3102629217
noncomputable def c32tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f03ccc0ff300c3c03c30000c030303c0c0fc30
noncomputable def c32tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcd000c40c31003c43ff03f3c033f03cfc0fff0
noncomputable def c32tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15600) c32tll c32tlr
noncomputable def c32trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x332000c830320f0c80fcd0f33403cd0cf343fcd
noncomputable def c32trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0f0e0300c3c0e03cc83f320c038030e
noncomputable def c32tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c32trl c32trr
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c32t⟩
theorem c32tll_closed : every (GhostNGram.checkLocal c32M c32S 2) c32tll.values = true := by
  decide +kernel
theorem c32tlr_closed : every (GhostNGram.checkLocal c32M c32S 2) c32tlr.values = true := by
  decide +kernel
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 2) c32tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15600) c32tll c32tlr (by decide +kernel) c32tll_closed c32tlr_closed
theorem c32trl_closed : every (GhostNGram.checkLocal c32M c32S 2) c32trl.values = true := by
  decide +kernel
theorem c32trr_closed : every (GhostNGram.checkLocal c32M c32S 2) c32trr.values = true := by
  decide +kernel
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 2) c32tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c32trl c32trr (by decide +kernel) c32trl_closed c32trr_closed
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 2) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 3166629217
noncomputable def c33tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf10c33400313cfc0fff0030c4ff303c3c0fc30000c0f0303ccc0fcf0
noncomputable def c33tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc030003c0f0e0f038030e0000c33320fcc830320cf343fcd0f0c8300e
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c33t⟩
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 2) c33tl.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 2) c33tr.values = true := by
  decide +kernel
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 2) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 3294629217
noncomputable def c34tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3343ff0000c400f10c3c03cf0000c0f0300ccc033f0
noncomputable def c34tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0c038030e030cc033200f340fcd0c0c80f32
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c34t⟩
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tl.values = true := by
  decide +kernel
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tr.values = true := by
  decide +kernel
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 2) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 3422629217
noncomputable def c35tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cd000c400f10c334f3f0000c0f0303c3c0fff0
noncomputable def c35tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0f0e030cc300e0c0c833320fcc8030e
noncomputable def c35t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c35tl c35tr
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c35t⟩
theorem c35tl_closed : every (GhostNGram.checkLocal c35M c35S 2) c35tl.values = true := by
  decide +kernel
theorem c35tr_closed : every (GhostNGram.checkLocal c35M c35S 2) c35tr.values = true := by
  decide +kernel
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 2) c35t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c35tl c35tr (by decide +kernel) c35tl_closed c35tr_closed
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 3486629217
noncomputable def c36tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03b30cd0c0cb3032f00c400f1000c0f030000c430cd
noncomputable def c36tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc03cf0f3fc3cc000fff0cc3333f0c380c333f0cff333
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 782) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c36t⟩
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 2) c36tl.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 2) c36tr.values = true := by
  decide +kernel
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 2) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 782) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 3614629217
noncomputable def c37tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b632810000ade4a0593a8def7c064eaf7bdf0000000032810001056f2c193a80037c00000000060193380001800001056c60193a806f7c0
noncomputable def c37tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x318382a7658c98def8550326f7be1558c9bdef855032601be1558c9806f8556326000e07400600009a10019056e6840c98def855
noncomputable def c37tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 54089758749) c37tll c37tlr
noncomputable def c37trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xc60df054e0018f7c1538006007054e031801c15380060df054e632601c2aa98c98df0aaa03260000e08002800040e000b056d0398c9bdf0aaa
noncomputable def c37trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x19055993c0060e0adb30000f82b6cc0063e0adb30000002185c0002b68617000b056d1980c98e0ab6e0326f82adb80000e0adb3
noncomputable def c37tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 53215167822) c37trl c37trr
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 53215275481) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1056def80df000e0f7bc6f7806f7c1438280018000), (unpackWindows 5 3 5 0x3193032606300060000), c37t⟩
theorem c37tll_closed : every (GhostNGram.checkLocal c37M c37S 2) c37tll.values = true := by
  decide +kernel
theorem c37tlr_closed : every (GhostNGram.checkLocal c37M c37S 2) c37tlr.values = true := by
  decide +kernel
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 2) c37tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 54089758749) c37tll c37tlr (by decide +kernel) c37tll_closed c37tlr_closed
theorem c37trl_closed : every (GhostNGram.checkLocal c37M c37S 2) c37trl.values = true := by
  decide +kernel
theorem c37trr_closed : every (GhostNGram.checkLocal c37M c37S 2) c37trr.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 2) c37tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 53215167822) c37trl c37trr (by decide +kernel) c37trl_closed c37trr_closed
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 2) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 53215275481) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 3678629217
noncomputable def c38tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf10c33400313cfc0fff0030c4ff303c3c0fc30000c0f0303ccc0fcf0
noncomputable def c38tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cc000f0f038030e03c3833320fcc830320cf343fcd0f0c8300e
noncomputable def c38t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c38tl c38tr
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c38t⟩
theorem c38tl_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tl.values = true := by
  decide +kernel
theorem c38tr_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tr.values = true := by
  decide +kernel
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 2) c38t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c38tl c38tr (by decide +kernel) c38tl_closed c38tr_closed
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 3806629217
noncomputable def c39tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3343ccd030c4fff0000c400f13f3c0ff303c3c0fc30000c0f0303ccc0f3f0
noncomputable def c39tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcc000f003cc0f0e030cc03f30f0383f320c0383c320ff3430320ccc8030e
noncomputable def c39t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c39tl c39tr
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c39t⟩
theorem c39tl_closed : every (GhostNGram.checkLocal c39M c39S 2) c39tl.values = true := by
  decide +kernel
theorem c39tr_closed : every (GhostNGram.checkLocal c39M c39S 2) c39tr.values = true := by
  decide +kernel
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 2) c39t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c39tl c39tr (by decide +kernel) c39tl_closed c39tr_closed
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 2590637217
noncomputable def c40t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f30c8c0e003c0f100c3c3000c4ccd
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c40t⟩
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  decide +kernel
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 2590653377
noncomputable def c41t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33f4c32303803100c3c30f0300f1
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c41t⟩
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  decide +kernel
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 2590653577
noncomputable def c42t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0c3cc323038cce00c40f100c3c30f0f0cfd
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c42t⟩
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  decide +kernel
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 2590693297
noncomputable def c43t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf003c30f3038cfd30c8cce0fc403103c40f000c3c300f3003d
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c43t⟩
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  decide +kernel
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 2590693377
noncomputable def c44tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f10f3003103c43f000c3c3033c0ff0
noncomputable def c44tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cfce003cc0e0ff4c320cc8cce
noncomputable def c44t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c44tl c44tr
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c44t⟩
theorem c44tl_closed : every (GhostNGram.checkLocal c44M c44S 1) c44tl.values = true := by
  decide +kernel
theorem c44tr_closed : every (GhostNGram.checkLocal c44M c44S 1) c44tr.values = true := by
  decide +kernel
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c44tl c44tr (by decide +kernel) c44tl_closed c44tr_closed
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 2590693497
noncomputable def c45tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303dc3f403103c43f10fc0ff000c3c3033c03fc
noncomputable def c45tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c00f0c3cccf3038cce0ff73fd30c8fce
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c45t⟩
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tl.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tr.values = true := by
  decide +kernel
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 2590701217
noncomputable def c46t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0c3ccce30c8c0e3f383f133f403100c3c3003c43fd
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c46t⟩
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  decide +kernel
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 2654709217
noncomputable def c47t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c303003c3ce3038cce3f38cfd03c43f10fc0030f0c00f000c4c32
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c47t⟩
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  decide +kernel
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 2718709217
noncomputable def c48t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30f3f38cce0f3830330c83f133f403100c3c3003c4c0e
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c48t⟩
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  decide +kernel
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 2974709217
noncomputable def c49tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf10c3f4fff0000c40c313f0c0ff30000c0f030030c0f3f0
noncomputable def c49tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03ce03f380f030fcc8300e0fff430320f0c83c0e
noncomputable def c49t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c49tl c49tr
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c49t⟩
theorem c49tl_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tl.values = true := by
  decide +kernel
theorem c49tr_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tr.values = true := by
  decide +kernel
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 2) c49t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c49tl c49tr (by decide +kernel) c49tl_closed c49tr_closed
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 3038709217
noncomputable def c50t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c0fce03c0c300e0c0c83f3200f3830fd030c400f13ffc000303c0c0f3f0000c43ffd
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 2 3 2 0xc0), c50t⟩
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 2) c50t.values = true := by
  decide +kernel
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 3166709217
noncomputable def c51tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fd0f3f40031030c400f13fcc0f3f0000c0f0303f0c0fff0
noncomputable def c51tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf030003c0fce0000c0c030c0383c0e0c0c83c320fcc803ce
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c51t⟩
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tl.values = true := by
  decide +kernel
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tr.values = true := by
  decide +kernel
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 2) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 3358709217
noncomputable def c52tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c703100c3c3000c40f1
noncomputable def c52tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf038c323038cfdcfc4ff1ffc7cfd
noncomputable def c52tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c52tll c52tlr
noncomputable def c52trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333ccccfcef3383cecf3bfce
noncomputable def c52trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3fc0f003f00f303c30f
noncomputable def c52tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c52trl c52trr
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c52t⟩
theorem c52tll_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tll.values = true := by
  decide +kernel
theorem c52tlr_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tlr.values = true := by
  decide +kernel
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c52tll c52tlr (by decide +kernel) c52tll_closed c52tlr_closed
theorem c52trl_closed : every (GhostNGram.checkLocal c52M c52S 1) c52trl.values = true := by
  decide +kernel
theorem c52trr_closed : every (GhostNGram.checkLocal c52M c52S 1) c52trr.values = true := by
  decide +kernel
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c52trl c52trr (by decide +kernel) c52trl_closed c52trr_closed
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 3806709217
noncomputable def c53t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff30003c0cf300f380f3300fcc30fd0c0c80031000c0f030003c4300e
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c53t⟩
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 2) c53t.values = true := by
  decide +kernel
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 2846717217
noncomputable def c54t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0f0cc0e030c00f33f403d03f403100c3c3003c4c32
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c54t⟩
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  decide +kernel
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 3102717217
noncomputable def c55t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0f0c00f0cc83fd30c8c0e03f403103c4cf000c3c303fc0cfd
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c55t⟩
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  decide +kernel
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 3166717217
noncomputable def c56tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3f403fd0c3f400f1003f40cfd000c4f3f03ffc0fc30000c0f0303fcc00c31
noncomputable def c56tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3c0fcf03f0c0f0300f0c000f0000c300e0f0383c320fff430320fcc80c03
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c56t⟩
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tl.values = true := by
  decide +kernel
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tr.values = true := by
  decide +kernel
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 2) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 3422717217
noncomputable def c57t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f0f3c3f33038cce003c0fd33f403100c3c3003c4c32
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c57t⟩
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  decide +kernel
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 3486717217
noncomputable def c58tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3038cf3f3f70fd33f4c32c0f40f1c3c403100c3c30c0c40fd
noncomputable def c58tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3c00fc03cff30fcf3f3ffcfc0f
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c58t⟩
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tl.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tr.values = true := by
  decide +kernel
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 3614717217
noncomputable def c59tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43f103f403100c3c300fc00f1
noncomputable def c59tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f0c3cfce30c8c0e33383f3
noncomputable def c59t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c59tl c59tr
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c59t⟩
theorem c59tl_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tl.values = true := by
  decide +kernel
theorem c59tr_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tr.values = true := by
  decide +kernel
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c59tl c59tr (by decide +kernel) c59tl_closed c59tr_closed
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 3678717217
noncomputable def c60t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f0c3cfce3038cce0fcc3fd03f4cfd03c4030f0c00310fc4c32
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c60t⟩
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  decide +kernel
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 2975045337
noncomputable def c61t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c8c0ef00c03100c000c30300f1
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c61t⟩
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  decide +kernel
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 2975045377
noncomputable def c62t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0e000fc0303c4c3200c0c0c00c400e
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c62t⟩
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  decide +kernel
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 2975045397
noncomputable def c63t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0ef00c0f100c0c0c00c4c32
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c63t⟩
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  decide +kernel
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 2975045537
noncomputable def c64t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30f3f38c0e333bc030fc403103c4c3c00c03f003f0c32
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c64t⟩
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  decide +kernel
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 2975045577
noncomputable def c65tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c320ccc80c31003c430320f0f0333c000c00c300c0f00031
noncomputable def c65tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf3033c30cfcc33c00cfc030f03800ce033380303
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c65t⟩
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tl.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tr.values = true := by
  decide +kernel
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 2) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 3295101217
noncomputable def c66tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xeceb18c63a0b3a8e318e8ecea38c63a0b3ac6318e8ecea000e3a0b3a80718e80000000060327480001802cea000e3a3b3a80718e8
noncomputable def c66tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b18ead340028e3ab4d003a38ead34002c63ab4d764e000f4940070000ca90001ab30a04000475661503b201eac740006acceb9
noncomputable def c66tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c66tll c66tlr
noncomputable def c66trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa3d5a6c8000475667503b20000e08002800050e016718c75541d9c631d55076601c75540598e31d55076638c75540070f56665
noncomputable def c66trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x76718eab6c0598e3aadb076638eab6c059c63aadb00000029c5c059807aadb000b1d5a6c800ec7569b2764e000120c1d9807aadb
noncomputable def c66tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3908397490) c66trl c66trr
noncomputable def c66t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24025439573) c66tl c66tr
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x231d0e3a00f51d587ab46311c6201c40018000), (unpackWindows 8 3 5 0x3a07641d980b3001cec9c0028000), c66t⟩
theorem c66tll_closed : every (GhostNGram.checkLocal c66M c66S 2) c66tll.values = true := by
  decide +kernel
theorem c66tlr_closed : every (GhostNGram.checkLocal c66M c66S 2) c66tlr.values = true := by
  decide +kernel
theorem c66tl_closed : every (GhostNGram.checkLocal c66M c66S 2) c66tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c66tll c66tlr (by decide +kernel) c66tll_closed c66tlr_closed
theorem c66trl_closed : every (GhostNGram.checkLocal c66M c66S 2) c66trl.values = true := by
  decide +kernel
theorem c66trr_closed : every (GhostNGram.checkLocal c66M c66S 2) c66trr.values = true := by
  decide +kernel
theorem c66tr_closed : every (GhostNGram.checkLocal c66M c66S 2) c66tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3908397490) c66trl c66trr (by decide +kernel) c66trl_closed c66trr_closed
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 2) c66t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24025439573) c66tl c66tr (by decide +kernel) c66tl_closed c66tr_closed
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 3295109217
noncomputable def c67tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3032cc0c800f1c03c4f0cdf00c40331000c3f030000c70331
noncomputable def c67tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf303cf00f0303f0c0f3c0cc000f0c038330eccc3b000f
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fcc00), c67t⟩
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tl.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tr.values = true := by
  decide +kernel
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 2) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 3295117217
noncomputable def c68t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3f30f3c3f00ff0cc00f0c3cc323337ccd03c4030f0c0031c3c4c0e
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c68t⟩
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  decide +kernel
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 3295181217
noncomputable def c69tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f40f100c3c3000c43f1
noncomputable def c69tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc33003cccefff4c323038fce
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c69t⟩
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tl.values = true := by
  decide +kernel
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tr.values = true := by
  decide +kernel
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 3295189217
noncomputable def c70tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc73f1c0c40f1c3c4ff0ffc0cf000c3c30f3c0031
noncomputable def c70tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf20fcbffd30c8cf20ff73fdc3f4cfdf3f4ffd
noncomputable def c70tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c70tll c70tlr
noncomputable def c70trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccccf33ff3bc330ccc3cecf38c0e3fcbff23338fce
noncomputable def c70trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccf0c3f30f003f00ff03cf0f
noncomputable def c70tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c70trl c70trr
noncomputable def c70t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c70tl c70tr
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c70t⟩
theorem c70tll_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tll.values = true := by
  decide +kernel
theorem c70tlr_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tlr.values = true := by
  decide +kernel
theorem c70tl_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c70tll c70tlr (by decide +kernel) c70tll_closed c70tlr_closed
theorem c70trl_closed : every (GhostNGram.checkLocal c70M c70S 1) c70trl.values = true := by
  decide +kernel
theorem c70trr_closed : every (GhostNGram.checkLocal c70M c70S 1) c70trr.values = true := by
  decide +kernel
theorem c70tr_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c70trl c70trr (by decide +kernel) c70trl_closed c70trr_closed
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c70tl c70tr (by decide +kernel) c70tl_closed c70tr_closed
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 3615045277
noncomputable def c71tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80f10fc4ccc00c00f00330031
noncomputable def c71tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc33003c033c038c0e3338c33
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c71t⟩
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tl.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tr.values = true := by
  decide +kernel
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 3615045337
noncomputable def c72tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30320f0c80c310ff300031003c430cc0f330030c000c00c3003c3033cc
noncomputable def c72tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffcc000f3c3ccfcf33cfccfc333cccc3c0e0fcc8300e3c0ccff33
noncomputable def c72t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c72tl c72tr
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c72t⟩
theorem c72tl_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tl.values = true := by
  decide +kernel
theorem c72tr_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tr.values = true := by
  decide +kernel
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 2) c72t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c72tl c72tr (by decide +kernel) c72tl_closed c72tr_closed
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 3615045377
noncomputable def c73tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x10ab5ad95c842ad6b657210a812d95c042a96b657210aa5ad95c842a002647000049dddc00000000060000049dd180042a002647010a812d95c
noncomputable def c73tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x842a04caee810a8000382000a0001438002c9dd50e00212776aa4108264eae10000ee8ca040003bbb28100200002aa4108364eae1
noncomputable def c73tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c73tll c73tlr
noncomputable def c73trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x10ab64ec76854e000120c10835b2756000b27755b810aa64ec76002096c9d5810825b2756842ad6caee80080132756042004c9d5800835b2756
noncomputable def c73trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x21276215e15b812d6cb856e96b5b2e15bb5ad6cb0000d93bb0c008364eec30000eeaa05c000264eec30020993bb0e15b80096cb
noncomputable def c73tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 43031) c73trl c73trr
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2270600833978) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x12775ad925b20264d93932735ad4b5a04b40048000), (unpackWindows 5 3 5 0x4215042a08400080000), c73t⟩
theorem c73tll_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tll.values = true := by
  decide +kernel
theorem c73tlr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tlr.values = true := by
  decide +kernel
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c73tll c73tlr (by decide +kernel) c73tll_closed c73tlr_closed
theorem c73trl_closed : every (GhostNGram.checkLocal c73M c73S 2) c73trl.values = true := by
  decide +kernel
theorem c73trr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73trr.values = true := by
  decide +kernel
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 43031) c73trl c73trr (by decide +kernel) c73trl_closed c73trr_closed
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 2) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2270600833978) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 3615045397
noncomputable def c74t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f303bc33003c0f100c0ccc00c4c32
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c74t⟩
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  decide +kernel
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 3615045537
noncomputable def c75t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30f3f38c0e333bc330fc403103c4cfc00c03f00ff0c32
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c75t⟩
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  decide +kernel
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 3743045217
noncomputable def c76t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f333bc33003cc3200c003103c4c0e
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c76t⟩
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  decide +kernel
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 3807173217
noncomputable def c77t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333c00f0c3cfce3038ccef0cc3fd0fc703d00c403033c03f003c4c32
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c77t⟩
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  decide +kernel
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 2591389257
noncomputable def c78t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0c3cc0e00c8c3233380f10fc40cc00c00f000c400d
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c78t⟩
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  decide +kernel
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 2847365397
noncomputable def c79t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3038303030c0f100c00cc00c4c32
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c79t⟩
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  decide +kernel
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 3487365397
noncomputable def c80tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e03c70f130c803100c00ccc333031
noncomputable def c80tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00fc03ccf3ccccf33fccfcf3
noncomputable def c80t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c80tl c80tr
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c80t⟩
theorem c80tl_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tl.values = true := by
  decide +kernel
theorem c80tr_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tr.values = true := by
  decide +kernel
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c80tl c80tr (by decide +kernel) c80tl_closed c80tr_closed
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 2591437437
noncomputable def c81t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0c3cccd30c8c0e03f003100c3c3030f00f1
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c81t⟩
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  decide +kernel
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 2847685217
noncomputable def c82t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0338303030cc3200c003103c4c0e
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c82t⟩
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  decide +kernel
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 3295717217
noncomputable def c83t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf0ccc00f0338c32303803303340f10034cf000c0c3000c43cd
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c83t⟩
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  decide +kernel
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 3295797217
noncomputable def c84tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff4ffdf3f703d33f43fd03c4031c0c4cf000c3c30f3c30f1
noncomputable def c84tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfc03ff33003fc0fccccc330ccc0ce30c8c0ec338f33
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c84t⟩
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tl.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tr.values = true := by
  decide +kernel
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 3487685217
noncomputable def c85tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ce30c8c0e03380f100c0031c0c70f1
noncomputable def c85tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00fc03ccf3ccccf33fccfcf3
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c85t⟩
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tl.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tr.values = true := by
  decide +kernel
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 4573501217
noncomputable def c86tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7f3103c733100c0c300cc4f31
noncomputable def c86tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c033003fcc2c3340023308c0e
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c86t⟩
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tl.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tr.values = true := by
  decide +kernel
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 4573573217
noncomputable def c87tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3083c203f43fd0008ff003c4cf000c0c300fc03f1
noncomputable def c87tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c333003c30f0f38fce30380ce3338033
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c87t⟩
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tl.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tr.values = true := by
  decide +kernel
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 4573581217
noncomputable def c88t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c30f3038cce00cc0fd00080f100c0c300fc40c2
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c88t⟩
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  decide +kernel
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 4573589217
noncomputable def c89t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c00e303803303f400200c0c3003c43c2
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c89t⟩
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  decide +kernel
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 3870613217
noncomputable def c90t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3800f0cc83cd00c8c0e03c4cf03fc033000c0c303cc00cd
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c90t⟩
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  decide +kernel
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 3870621277
noncomputable def c91tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cc7f3103c433100c0c30f033331
noncomputable def c91tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc0e003ccf2c334032c0cbcf2
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c91t⟩
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tl.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tr.values = true := by
  decide +kernel
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 3870621377
noncomputable def c92t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03233c8c0e0cc40f100c0c30f0300cd
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c92t⟩
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  decide +kernel
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 3998637217
noncomputable def c93t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0e0c0c0cd00c0c3003c4032
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c93t⟩
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  decide +kernel
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 4126637217
noncomputable def c94t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3038303030c0cd00c0c3003c4032
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c94t⟩
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  decide +kernel
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 4254637217
noncomputable def c95t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c00f30380320cc8f0e0334ff003c4f3000c0c3033c03cd
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c95t⟩
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  decide +kernel
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 4638637217
noncomputable def c96tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c80cdc334032c3c4cf100c0c3003c7cf1
noncomputable def c96tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f003f00f303cf33f038333cccff33
noncomputable def c96t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c96tl c96tr
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c96t⟩
theorem c96tl_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tl.values = true := by
  decide +kernel
theorem c96tr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tr.values = true := by
  decide +kernel
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c96tl c96tr (by decide +kernel) c96tl_closed c96tr_closed
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 4766637217
noncomputable def c97tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ec334032c0cb0f100c0c3003c40cd
noncomputable def c97tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00fc03ccf3ccccf33fccfcf3
noncomputable def c97t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c97tl c97tr
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c97t⟩
theorem c97tl_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tl.values = true := by
  decide +kernel
theorem c97tr_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tr.values = true := by
  decide +kernel
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c97tl c97tr (by decide +kernel) c97tl_closed c97tr_closed
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 4958637217
noncomputable def c98t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc00f30380320cc8f0e0334ff003c4f3000c0c3033c03cd
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c98t⟩
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  decide +kernel
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 3870693297
noncomputable def c99tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03f73ff1003f4cff103fc70ff10ffc400f10c33330ccc0fc000300c0c003f030fc300f1
noncomputable def c99tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfc3ccf0f0fc3c0f0fc003cc00fc3c3cf3ce0cf3b33ce30fcb003200fcb03f20c038000f
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c99t⟩
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tl.values = true := by
  decide +kernel
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tr.values = true := by
  decide +kernel
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 2) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 3870701277
noncomputable def c100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd00cb3f13fc40fd03c70f100c0c3030303f1
noncomputable def c100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3f00f0c3f30f333bcce03cb0f2303800f
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c100t⟩
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tl.values = true := by
  decide +kernel
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tr.values = true := by
  decide +kernel
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 3870709237
noncomputable def c101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f1c3c4ccc00c0c30c033ccc
noncomputable def c101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc0e003cff200c83f2cfcbff2
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c101t⟩
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tl.values = true := by
  decide +kernel
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tr.values = true := by
  decide +kernel
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 3870709297
noncomputable def c102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cc0e003cff20fcb3f2ffcb0fdc3c40fdf33003030c0ccc03c4032
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c102t⟩
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  decide +kernel
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 3870709437
noncomputable def c103t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0f0f0c038003200fc833ce003f430fc003c7f030000c030303c0f0f0fd
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c103t⟩
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 2) c103t.values = true := by
  decide +kernel
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 3870709457
noncomputable def c104tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0f4f031003c700f10c0f030fc000c03030fc0c330fc
noncomputable def c104tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fcb00f200fcb03f2000cbf032c03f4f0fdfc3f400f2
noncomputable def c104tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c104tll c104tlr
noncomputable def c104trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3ff3ce0003f000f0cf3b33ce0c03830cecc338f3ce
noncomputable def c104trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc3c3f0fcfc3cff0fc3c3ccf0f30c3fc30f03c3fcf0f
noncomputable def c104tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197391) c104trl c104trr
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c104t⟩
theorem c104tll_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tll.values = true := by
  decide +kernel
theorem c104tlr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tlr.values = true := by
  decide +kernel
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c104tll c104tlr (by decide +kernel) c104tll_closed c104tlr_closed
theorem c104trl_closed : every (GhostNGram.checkLocal c104M c104S 2) c104trl.values = true := by
  decide +kernel
theorem c104trr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104trr.values = true := by
  decide +kernel
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197391) c104trl c104trr (by decide +kernel) c104trl_closed c104trr_closed
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 2) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 3870709477
noncomputable def c105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c80fdc3f4032f3f00f100c0c3033f30f1
noncomputable def c105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f003f00f303cc0ecfc8ff2ffcbc0e
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c105t⟩
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tl.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tr.values = true := by
  decide +kernel
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 3870709497
noncomputable def c106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3c40fdc3f7cfc00c0c3033f00f1
noncomputable def c106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00fc03fff20fcb3f23fc8c0e
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c106t⟩
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tl.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tr.values = true := by
  decide +kernel
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 4126717217
noncomputable def c107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033cc0e000c3c303f403200c0c3003c400e
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c107t⟩
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  decide +kernel
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 4254717217
noncomputable def c108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3c383c30cc83fd00c8c0e03c4cf03fc033000c0c303cc00fd
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c108t⟩
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  decide +kernel
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 4638717217
noncomputable def c109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33bc0e033b032f3f4032303b0fdf3c40fdc3c403030c00f133c4cfd
noncomputable def c109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff03f00f303c3cfffcf3f33fcff33ccccf330fcc00f
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c109t⟩
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tl.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tr.values = true := by
  decide +kernel
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 4766717217
noncomputable def c110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cccf30cfc330fcc032c0380f100c0c3003f4c0e
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c110t⟩
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  decide +kernel
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 4255045577
noncomputable def c111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8032c0c80f100c003cc0f30f1
noncomputable def c111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f00f303cc0333cbcf2303800f
noncomputable def c111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c111tl c111tr
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c111t⟩
theorem c111tl_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tl.values = true := by
  decide +kernel
theorem c111tr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tr.values = true := by
  decide +kernel
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c111tl c111tr (by decide +kernel) c111tl_closed c111tr_closed
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 4255045597
noncomputable def c112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330c00f3c0cf0e300c0c30cc80f100c803c00c03300cf0c0e
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c112t⟩
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  decide +kernel
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 4319173217
noncomputable def c113tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc4ff103c70f10fc43f0cfc30f000c00f033c0ff0
noncomputable def c113tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3cb0320ccb3320ff73fdc0f433dccf4032
noncomputable def c113tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c113tll c113tlr
noncomputable def c113trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfceff38ccef33b3cecc38f0ecfcb00e303b0ce
noncomputable def c113trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3c30fcc3cf0f003f00f3c0ccc33f0cc0f
noncomputable def c113tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c113trl c113trr
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c113t⟩
theorem c113tll_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tll.values = true := by
  decide +kernel
theorem c113tlr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tlr.values = true := by
  decide +kernel
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c113tll c113tlr (by decide +kernel) c113tll_closed c113tlr_closed
theorem c113trl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113trl.values = true := by
  decide +kernel
theorem c113trr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113trr.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c113trl c113trr (by decide +kernel) c113trl_closed c113trr_closed
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 4575117217
noncomputable def c114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330f303c30f003cc0e30cf00fc0c8ccd00c80f100c3c30c3c40f2
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c114t⟩
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  decide +kernel
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 4575181217
noncomputable def c115tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc7ff000c3c30f3c00f1
noncomputable def c115tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80f2c3c80320ff73fd3ff7032
noncomputable def c115tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c115tll c115tlr
noncomputable def c115trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33cf38fceff38ccec038c0ec33bcce
noncomputable def c115trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf0f333c30f003f00f303f30f
noncomputable def c115tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c115trl c115trr
noncomputable def c115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c115tl c115tr
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c115t⟩
theorem c115tll_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tll.values = true := by
  decide +kernel
theorem c115tlr_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tlr.values = true := by
  decide +kernel
theorem c115tl_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c115tll c115tlr (by decide +kernel) c115tll_closed c115tlr_closed
theorem c115trl_closed : every (GhostNGram.checkLocal c115M c115S 1) c115trl.values = true := by
  decide +kernel
theorem c115trr_closed : every (GhostNGram.checkLocal c115M c115S 1) c115trr.values = true := by
  decide +kernel
theorem c115tr_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c115trl c115trr (by decide +kernel) c115trl_closed c115trr_closed
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c115tl c115tr (by decide +kernel) c115tl_closed c115tr_closed
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 4575189217
noncomputable def c116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffd00c80f133f43fdf3c0ff000c3c3033c3ff0
noncomputable def c116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3c3333ccc00f0f3b3cec038c0ec338c33
noncomputable def c116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c116tl c116tr
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c116t⟩
theorem c116tl_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tl.values = true := by
  decide +kernel
theorem c116tr_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tr.values = true := by
  decide +kernel
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c116tl c116tr (by decide +kernel) c116tl_closed c116tr_closed
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 4895045337
noncomputable def c117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc00f3cccf0e30cccf30cc80f100c80cc00c03300f30c0e
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c117t⟩
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  decide +kernel
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 4895045357
noncomputable def c118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cc7f3103c433100c00ccc333331
noncomputable def c118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00fc03cc0ec0c8cf2f3c8c33
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c118t⟩
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tl.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tr.values = true := by
  decide +kernel
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 4895045397
noncomputable def c119tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33c8ccf2003c80032300c8c0f2003c40ccc3333000cc000c00cf03033003f1
noncomputable def c119tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330fccc3f300f0003c300f00c3c03330cccc30330c3383ccecc0cf3333
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c119t⟩
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 2) c119tl.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 2) c119tr.values = true := by
  decide +kernel
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 2) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part174
