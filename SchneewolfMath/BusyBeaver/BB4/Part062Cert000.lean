import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part062
noncomputable def c0M : Machine 4 := unpackMachine4 79389247
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe000cc32033403233c80310cc40cc00000c00f3000d
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 143389247
noncomputable def c1t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe000cc32033403233c80310cc40cc00000c00f3000d
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1t⟩
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  decide +kernel
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 207389247
noncomputable def c2t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe000cc32033403233c80310cc40cc00000c00f3000d
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2t⟩
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  decide +kernel
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 271389247
noncomputable def c3t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe000cc32033403233c80310cc40cc00000c00f3000d
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3t⟩
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  decide +kernel
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 399389247
noncomputable def c4t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe000cc32033403233c80310cc40cc00000c00f3000d
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c4t⟩
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  decide +kernel
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 463389247
noncomputable def c5t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe000cc32033403233c80310cc40cc00000c00f3000d
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c5t⟩
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  decide +kernel
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 527389247
noncomputable def c6t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe000cc32033403233c80310cc40cc00000c00f3000d
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c6t⟩
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  decide +kernel
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 591389247
noncomputable def c7t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe000cc32033403233c80310cc40cc00000c00f3000d
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c7t⟩
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  decide +kernel
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 719389247
noncomputable def c8t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3803330c80cd00c8cf20cc43cc00c40c00000c00033000d
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c8t⟩
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  decide +kernel
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 783389247
noncomputable def c9tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc310cc4031cf30fccc0c70cc33330c000000c003303cc
noncomputable def c9tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x38033f0c8cf2f3cb0cd00cb00d3cc400d0334c32
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c9t⟩
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tl.values = true := by
  decide +kernel
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tr.values = true := by
  decide +kernel
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 847389247
noncomputable def c10t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe00ccc32033403233c80310cc40cc00000c00f3000d
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c10t⟩
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  decide +kernel
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 911389247
noncomputable def c11t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3300ccc3333c803230c800e00340310cc40cc00000c00f300cd
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c11t⟩
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  decide +kernel
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 1039389247
noncomputable def c12t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe00ccc32033403233c80310cc40cc00000c00f3000d
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c12t⟩
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  decide +kernel
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 1103389247
noncomputable def c13tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf10cc40f133c43cc00000c00330031
noncomputable def c13tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033303bc0e00cccf2033403230c800e
noncomputable def c13t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c13tl c13tr
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c13t⟩
theorem c13tl_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tl.values = true := by
  decide +kernel
theorem c13tr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tr.values = true := by
  decide +kernel
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c13tl c13tr (by decide +kernel) c13tl_closed c13tr_closed
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 1231389247
noncomputable def c14t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fcc00f300fcc000e0c0c830f2000cc00cd00cc4000d00f3000000030000cc000c40032
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c14t⟩
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 2) c14t.values = true := by
  decide +kernel
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 159389247
noncomputable def c15t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe000cc32033403233c80310cc40cc00000c00f3000d
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c15t⟩
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  decide +kernel
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 287389247
noncomputable def c16t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe000cc32033403233c80310cc40cc00000c00f3000d
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c16t⟩
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  decide +kernel
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 799389247
noncomputable def c17tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc310cc4031cf30fccc0c70cc33330c000000c003303cc
noncomputable def c17tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c0cfcf2f0c8cf2003b0cd00cb00d3cc400d0334c32
noncomputable def c17t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c17tl c17tr
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c17t⟩
theorem c17tl_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tl.values = true := by
  decide +kernel
theorem c17tr_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tr.values = true := by
  decide +kernel
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c17tl c17tr (by decide +kernel) c17tl_closed c17tr_closed
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 927389247
noncomputable def c18t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3300ccc3333c803230c800e00340310cc40cc00000c00f300cd
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c18t⟩
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  decide +kernel
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 111389247
noncomputable def c19tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303130c4fcc0f333cc00c40ccc3300c00003000c300ccc
noncomputable def c19tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e300ccf230cbc32f3c80cdc33400dccc4f31c034032
noncomputable def c19t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c19tl c19tr
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c19t⟩
theorem c19tl_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tl.values = true := by
  decide +kernel
theorem c19tr_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tr.values = true := by
  decide +kernel
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c19tl c19tr (by decide +kernel) c19tl_closed c19tr_closed
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 175389247
noncomputable def c20tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30310cc73cc3f3003103330cc00000c0c3003cc
noncomputable def c20tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300ccf2f3c803ec3340323cc400d0334c32
noncomputable def c20t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c20tl c20tr
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c20t⟩
theorem c20tl_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tl.values = true := by
  decide +kernel
theorem c20tr_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tr.values = true := by
  decide +kernel
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c20tl c20tr (by decide +kernel) c20tl_closed c20tr_closed
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 303389247
noncomputable def c21tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc73313f30031c0c70cc0f330c000000c003333cc
noncomputable def c21tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003300fcf200f800300c8c3200340cdc334cf2
noncomputable def c21t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c21tl c21tr
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c21t⟩
theorem c21tl_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tl.values = true := by
  decide +kernel
theorem c21tr_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tr.values = true := by
  decide +kernel
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c21tl c21tr (by decide +kernel) c21tl_closed c21tr_closed
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 431389247
noncomputable def c22t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf8c0330c80cd00c8cf20cc43cc00c400c00000c0033000d
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c22t⟩
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  decide +kernel
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 495389247
noncomputable def c23t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e300cc32033403233c80310cc40cc00000c00f3000d
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c23t⟩
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  decide +kernel
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 559389247
noncomputable def c24t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e300cc32033403233c80310cc40cc00000c00f3000d
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c24t⟩
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  decide +kernel
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 815389247
noncomputable def c25tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c7c31ff333cc3f30031f3330cc33330c000000c003303cc
noncomputable def c25tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf8c3333c8c32f0cbcf2c33700d0337f31ccc4f310034032
noncomputable def c25t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c25tl c25tr
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c25t⟩
theorem c25tl_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tl.values = true := by
  decide +kernel
theorem c25tr_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tr.values = true := by
  decide +kernel
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c25tl c25tr (by decide +kernel) c25tl_closed c25tr_closed
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 879389247
noncomputable def c26tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c4331cf30fcc00c70cc33330c000000c003303cc
noncomputable def c26tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c33f0c8cf2f3cb0cd00cb00d3cc400d0334c32
noncomputable def c26t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c26tl c26tr
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c26t⟩
theorem c26tl_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tl.values = true := by
  decide +kernel
theorem c26tr_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tr.values = true := by
  decide +kernel
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c26tl c26tr (by decide +kernel) c26tl_closed c26tr_closed
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 943389247
noncomputable def c27t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc3333c803230c803e00340310cc40cc00000c00f300cd
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c27t⟩
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  decide +kernel
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 1071389247
noncomputable def c28t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e30ccc32033403233c80310cc40cc00000c00f3000d
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c28t⟩
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  decide +kernel
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 1135389247
noncomputable def c29t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e30ccc32033403233c80310cc40cc00000c00f3000d
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c29t⟩
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  decide +kernel
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 127389247
noncomputable def c30t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf80c330c80cd00c8cf20cc43cc00c400c00000c0033000d
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c30t⟩
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  decide +kernel
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 767389247
noncomputable def c31tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c4331cf30fcc00c40ccc3330c000000c030303cc
noncomputable def c31tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cccf2f3c803ec3340323cc400d0334c32
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c31t⟩
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tl.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tr.values = true := by
  decide +kernel
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 1474597247
noncomputable def c32t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003cc32033403233c80310cc40cc00000c00f3000d
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c32t⟩
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  decide +kernel
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 2754597247
noncomputable def c33t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003cc32033403233c80310cc40cc00000c00f3000d
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c33t⟩
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  decide +kernel
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 4034597247
noncomputable def c34t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003cc32033403233c80310cc40cc00000c00f3000d
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c34t⟩
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  decide +kernel
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 5314597247
noncomputable def c35t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003cc32033403233c80310cc40cc00000c00f3000d
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c35t⟩
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  decide +kernel
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 7874597247
noncomputable def c36t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003cc32033403233c80310cc40cc00000c00f3000d
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c36t⟩
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  decide +kernel
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 9154597247
noncomputable def c37t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003cc32033403233c80310cc40cc00000c00f3000d
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c37t⟩
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  decide +kernel
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 10434597247
noncomputable def c38t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003cc32033403233c80310cc40cc00000c00f3000d
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c38t⟩
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  decide +kernel
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 11714597247
noncomputable def c39t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003cc32033403233c80310cc40cc00000c00f3000d
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c39t⟩
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  decide +kernel
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 14274597247
noncomputable def c40t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc03f30c80cd00c8cf20cc43cc00c40c00000c00033000d
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c40t⟩
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  decide +kernel
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 15554597247
noncomputable def c41tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc310cc4031cf30fccc0c70cc33330c000000c003303cc
noncomputable def c41tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03ff0c8cf2f3cb0cd00cb00d3cc400d0334c32
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c41t⟩
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tl.values = true := by
  decide +kernel
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tr.values = true := by
  decide +kernel
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 16834597247
noncomputable def c42t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300fcc32033403233c80310cc40cc00000c00f3000d
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c42t⟩
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  decide +kernel
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 20674597247
noncomputable def c43t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300fcc32033403233c80310cc40cc00000c00f3000d
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c43t⟩
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  decide +kernel
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 23234597247
noncomputable def c44tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3433100340cd03303cc00000c00f00031
noncomputable def c44tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff000c03f03fc3f230c80f233c8ff2
noncomputable def c44t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c44tl c44tr
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c44t⟩
theorem c44tl_closed : every (GhostNGram.checkLocal c44M c44S 1) c44tl.values = true := by
  decide +kernel
theorem c44tr_closed : every (GhostNGram.checkLocal c44M c44S 1) c44tr.values = true := by
  decide +kernel
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c44tl c44tr (by decide +kernel) c44tl_closed c44tr_closed
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 1794597247
noncomputable def c45t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003cc32033403233c80310cc40cc00000c00f3000d
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c45t⟩
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  decide +kernel
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 3074597247
noncomputable def c46t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003cc32033403233c80310cc40cc00000c00f3000d
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c46t⟩
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  decide +kernel
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 4354597247
noncomputable def c47t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003cc32033403233c80310cc40cc00000c00f3000d
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c47t⟩
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  decide +kernel
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 14594597247
noncomputable def c48t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc03f30c80cd00c8cf20cc43cc00c40c00000c00033000d
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c48t⟩
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  decide +kernel
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 17154597247
noncomputable def c49t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300fcc32033403233c80310cc40cc00000c00f3000d
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c49t⟩
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  decide +kernel
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 2306597247
noncomputable def c50t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f0334c3233c80310cc40cc00000c00f3000d
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c50t⟩
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  decide +kernel
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 3586597247
noncomputable def c51t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f0334c3233c80310cc40cc00000c00f3000d
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c51t⟩
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  decide +kernel
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 4866597247
noncomputable def c52t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003cc32033403233c80310cc40cc00000c00f3000d
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c52t⟩
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  decide +kernel
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 15106597247
noncomputable def c53t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fcc3200340cd33c83cc00c40c00000c000330331
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c53t⟩
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  decide +kernel
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 16386597247
noncomputable def c54tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c4c31cf30fcc00c70cc33330c000000c003303cc
noncomputable def c54tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03ff0c8cf2f3c80cdc33400dccc4f31c034c32
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c54t⟩
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tl.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tr.values = true := by
  decide +kernel
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 17666597247
noncomputable def c55t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f0334c3233c80310cc40cc00000c00f3000d
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c55t⟩
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  decide +kernel
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 2434597247
noncomputable def c56tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd00c433100340cc00003c000303cc
noncomputable def c56tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033cff230c80f233c8033
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c56t⟩
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tl.values = true := by
  decide +kernel
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tr.values = true := by
  decide +kernel
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 3714597247
noncomputable def c57tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33433100343cc00003c00330031
noncomputable def c57tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033cff230c80f233c8033
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c57t⟩
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tl.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tr.values = true := by
  decide +kernel
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 15234597247
noncomputable def c58tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf300ccc330ccccf00fc00000c000f00c0c
noncomputable def c58tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d3cc400dc0343313f30031c0c7331
noncomputable def c58tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c58tll c58tlr
noncomputable def c58trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf203cb0f233cb3cd03370cd0f34c32
noncomputable def c58trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0fcc03f03fc033cfc8ff2ffc80f3
noncomputable def c58tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c58trl c58trr
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c58t⟩
theorem c58tll_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tll.values = true := by
  decide +kernel
theorem c58tlr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tlr.values = true := by
  decide +kernel
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c58tll c58tlr (by decide +kernel) c58tll_closed c58tlr_closed
theorem c58trl_closed : every (GhostNGram.checkLocal c58M c58S 1) c58trl.values = true := by
  decide +kernel
theorem c58trr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58trr.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c58trl c58trr (by decide +kernel) c58trl_closed c58trr_closed
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 16514597247
noncomputable def c59tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcc00c4ccc0f333cc3f000cc00003c0cf030cc
noncomputable def c59tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc334c0d0c3730d3cc400d30c4331ccc700d
noncomputable def c59tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c59tll c59tlr
noncomputable def c59trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfcb0f233cbcf230cbc320f373cd3f340f2
noncomputable def c59trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ff03cc3f3ffc8033c0cc03f
noncomputable def c59tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c59trl c59trr
noncomputable def c59t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c59tl c59tr
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c59t⟩
theorem c59tll_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tll.values = true := by
  decide +kernel
theorem c59tlr_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tlr.values = true := by
  decide +kernel
theorem c59tl_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c59tll c59tlr (by decide +kernel) c59tll_closed c59tlr_closed
theorem c59trl_closed : every (GhostNGram.checkLocal c59M c59S 1) c59trl.values = true := by
  decide +kernel
theorem c59trr_closed : every (GhostNGram.checkLocal c59M c59S 1) c59trr.values = true := by
  decide +kernel
theorem c59tr_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c59trl c59trr (by decide +kernel) c59trl_closed c59trr_closed
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c59tl c59tr (by decide +kernel) c59tl_closed c59tr_closed
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 1093837247
noncomputable def c60tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc03430d03c4c313cc400d3f300cc33333000003000c300031
noncomputable def c60tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3333ccc0333038f0e30ccf32fcc8c3203370cdf0cbcf2
noncomputable def c60t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c60tl c60tr
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c60t⟩
theorem c60tl_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tl.values = true := by
  decide +kernel
theorem c60tr_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tr.values = true := by
  decide +kernel
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c60tl c60tr (by decide +kernel) c60tl_closed c60tr_closed
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 1097037247
noncomputable def c61t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033f03803330cbcf10034c0ec3c703103c70cc00000cc00c4cf1
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c61t⟩
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  decide +kernel
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 1100237247
noncomputable def c62tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc340f100340cc0000cc03f00031
noncomputable def c62tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc0e3c3b0f230cb3323ccb3f2
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c62t⟩
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tl.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tr.values = true := by
  decide +kernel
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 1132237247
noncomputable def c63tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330d033400dc03430d3f3003100000cc33300f1
noncomputable def c63tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333cccf3e00ccc33fccbcf230cbc323cc8c3e
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c63t⟩
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tl.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tr.values = true := by
  decide +kernel
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 197877247
noncomputable def c64t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300ccc330cb33dc0cb00e00f4031c0c40cc0000cc0c33033d
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c64t⟩
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  decide +kernel
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 201077247
noncomputable def c65t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300ccc330cb33dc0cb00e00f4031c0c40cc0000cc0c33033d
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c65t⟩
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  decide +kernel
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 213877247
noncomputable def c66t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300ccc3c0c8c32c03803100f4cc00000c00033033d
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c66t⟩
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  decide +kernel
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 217077247
noncomputable def c67tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d00c703130c70cc0000cc00330ccc
noncomputable def c67tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330f00e300cc320cf733dc0cbc32
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c67t⟩
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tl.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tr.values = true := by
  decide +kernel
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 220277247
noncomputable def c68t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03330f03230cb00e00c403d0000cc0033033d
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c68t⟩
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  decide +kernel
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 223477247
noncomputable def c69t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03330f03230cb00e00c403d0000cc0033033d
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c69t⟩
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  decide +kernel
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 229877247
noncomputable def c70t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x330f03e300f0320cf733d30c803d00c703103300003000cc0c33303d
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c70t⟩
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  decide +kernel
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 233077247
noncomputable def c71tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d00c703130c70cc0000cc00330ccc
noncomputable def c71tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330f03e300cc320cf733dc0cbc32
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c71t⟩
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tl.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tr.values = true := by
  decide +kernel
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 236277247
noncomputable def c72t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300ccc330cb33dc0cb03e00f4031c0c40cc0000cc0c33033d
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c72t⟩
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  decide +kernel
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 239477247
noncomputable def c73t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300ccc330cb33dc0cb03e00f4031c0c40cc0000cc0c33033d
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c73t⟩
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  decide +kernel
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 245877247
noncomputable def c74t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03330f03230cb03e00c403d0000cc0033033d
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c74t⟩
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  decide +kernel
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 255477247
noncomputable def c75t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03330f03230cb03e00c403d0000cc0033033d
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c75t⟩
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  decide +kernel
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 1173877247
noncomputable def c76t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330cc0ce0f38f3330c803d0cf40cc000030000c4f32
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c76t⟩
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  decide +kernel
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 8898677247
noncomputable def c77t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf33ccc333cccff330c803d0cf40cc000030000c4f32
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c77t⟩
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  decide +kernel
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 399501247
noncomputable def c78t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300300f4c3230380310000c0003300f1
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c78t⟩
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  decide +kernel
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 527501247
noncomputable def c79t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cc3230380f100000cc00c403d
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c79t⟩
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  decide +kernel
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 719501247
noncomputable def c80t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccc0ef03b03df3c403d30cb0f1c0c40f1c33000030000cc00c4cf1
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c80t⟩
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  decide +kernel
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 1039501247
noncomputable def c81t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf333c3ccf0e3cc8c0ec0cc33d03c403d03300003300fc000c4c32
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c81t⟩
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  decide +kernel
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 239517247
noncomputable def c82tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3032000f8033d30cf4c0320033000310000030c0cc300003d
noncomputable def c82tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf30f30c30330c3cc3cc00c00c300cf8c33e0c00c30c3
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c82t⟩
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 2) c82tl.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 2) c82tr.values = true := by
  decide +kernel
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 2) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 844317247
noncomputable def c83t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccc0e3c3b0f2ccc8f32cfcb03200f433d03300003300fc000c4c32
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c83t⟩
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  decide +kernel
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 4738717247
noncomputable def c84t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3c0f3303f0f2ccc8f32cfcb03200f433d03300003300fc000c4c32
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c84t⟩
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  decide +kernel
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 1093917247
noncomputable def c85t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cfcce03ccc32ffc403d333b3f1c0c43f1c330000c0300cc00c4ff1
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c85t⟩
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  decide +kernel
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 1097117247
noncomputable def c86t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcccf30fccfce30c8cce03cc3fdc0f70fd0fc4000033003100f73fd
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c86t⟩
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  decide +kernel
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 1100317247
noncomputable def c87tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7ab6254000362928100000ab4a077be00eb76c2ef803addb25be00eb76c00000008a0405e00eb76cdf24001f16000280eb76c2f24001f16000000001000000002dc5005e0007c489724001f16392e00eb76c
noncomputable def c87tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2ef67ab77c405d9eaddf1e4b67ab77c65c91eaddf1000a7ab77c4bc91eaddf1df247ab77c65be00f8dc9e4b803e3724bbe00f8dc9df1c001eab40570007aad2f1c001eab65c70007aad017803e37277be00f8dc9
noncomputable def c87tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1879050925) c87tll c87tlr
noncomputable def c87trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1787ab651a5bd80f5e36def603d78db92d80f5e362f2403d78d805d80f5e362ef603d78d8002d5b1e2697240002c7b7c90000b1ee4ac0000e0b7bd9eaddf1000a03e37c4bc90000382000a00016280028015e36
noncomputable def c87trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xdef803d5aecbbe00f56bb96f803d5aec05e00f56bb00000055aec00280f56bbe4b803d5aef7cd80075e22f36001d78a5cd80075e2def8001e55b92e00079562ef8001e55a5be00079560176001d78800055b1483
noncomputable def c87tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25232935254) c87trl c87trr
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2593521327601) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x7a8015ab627ab40038000), (unpackWindows 15 3 5 0x1bdf25be177ce4b802f37bdcb7b2ef7c96c05def9297245e480028000), c87t⟩
theorem c87tll_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tll.values = true := by
  decide +kernel
theorem c87tlr_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tlr.values = true := by
  decide +kernel
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1879050925) c87tll c87tlr (by decide +kernel) c87tll_closed c87tlr_closed
theorem c87trl_closed : every (GhostNGram.checkLocal c87M c87S 2) c87trl.values = true := by
  decide +kernel
theorem c87trr_closed : every (GhostNGram.checkLocal c87M c87S 2) c87trr.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25232935254) c87trl c87trr (by decide +kernel) c87trl_closed c87trr_closed
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 2) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2593521327601) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 1125917247
noncomputable def c88t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cfcfe03ccc32ffc403d33fb3f1c0c43f1c330000f0300cc00c4ff1
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c88t⟩
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  decide +kernel
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 2767365267
noncomputable def c89t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003c00e30c8cf203380310cc40cc00000c00f30032
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c89t⟩
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  decide +kernel
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 15567365267
noncomputable def c90tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc310cc4031cf30fccc0c70cc33330c000000c003303cc
noncomputable def c90tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03fc0380cec338cf2f3c8c323cc4032f0c800e
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c90t⟩
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tl.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tr.values = true := by
  decide +kernel
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 16847365267
noncomputable def c91t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300fc00e30c8cf203380310cc40cc00000c00f30032
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c91t⟩
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  decide +kernel
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 21967365267
noncomputable def c92tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33313cc70313f300310cc70cc0f330c000000c003333cc
noncomputable def c92tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00c03f033b0ce000fcf20038c32c3c403233c8c0e
noncomputable def c92t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c92tl c92tr
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c92t⟩
theorem c92tl_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tl.values = true := by
  decide +kernel
theorem c92tr_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tr.values = true := by
  decide +kernel
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c92tl c92tr (by decide +kernel) c92tl_closed c92tr_closed
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 3087365267
noncomputable def c93t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003c00e30c8cf203380310cc40cc00000c00f30032
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c93t⟩
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  decide +kernel
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 17167365267
noncomputable def c94t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300fc00e30c8cf203380310cc40cc00000c00f30032
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c94t⟩
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  decide +kernel
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 18447365267
noncomputable def c95t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300c03f0338cf2003800300c80310cc40cc00000c00f30c32
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c95t⟩
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  decide +kernel
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 22287365267
noncomputable def c96t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc003c00cc0e33c800e03380320cc40f10f3000003000cc00c4c32
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c96t⟩
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  decide +kernel
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 719501267
noncomputable def c97tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c0c40f1c3c70cc0000c000330031
noncomputable def c97tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc0e00cc00e00f703d30c8c0e
noncomputable def c97t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c97tl c97tr
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c97t⟩
theorem c97tl_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tl.values = true := by
  decide +kernel
theorem c97tr_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tr.values = true := by
  decide +kernel
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c97tl c97tr (by decide +kernel) c97tl_closed c97tr_closed
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 719517267
noncomputable def c98tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x31000f4330c0fc3000cc0cf003fc00000030000c300300c
noncomputable def c98tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc000e000cc00f3303c8c3f203cf4c0320c0c8cff2
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c98t⟩
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tl.values = true := by
  decide +kernel
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tr.values = true := by
  decide +kernel
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 2) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 3599365267
noncomputable def c99t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f33c800e03380310cc40cc00000c00f30c32
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c99t⟩
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  decide +kernel
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 16399365267
noncomputable def c100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c4c31cf30fcc00c70cc33330c000000c003303cc
noncomputable def c100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03fc0380cec338cf2f3c8c32ccc4f31f0c800e
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c100t⟩
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tl.values = true := by
  decide +kernel
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tr.values = true := by
  decide +kernel
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 17679365267
noncomputable def c101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f33c800e03380310cc40cc00000c00f30c32
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c101t⟩
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  decide +kernel
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 18959365267
noncomputable def c102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3300fc0ce33c800e00cc0310cc40cc00000c00f30c32
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c102t⟩
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  decide +kernel
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 17807365267
noncomputable def c103tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf2000c40f310c0c803cc0000003c0003300fcc
noncomputable def c103tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff000ccc033000fc00ce0cfc8000e0c03803ce
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c103t⟩
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tl.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tr.values = true := by
  decide +kernel
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 2) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 22927365267
noncomputable def c104tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fccc3f30cfccccf30c3cc0cf300fcc00f3000ccc033303c00000003c030f0303cc
noncomputable def c104tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc703f10c3c700f1303c730f1cfcc4cf310fcc40f31000c70031c3cc400f1
noncomputable def c104tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212940) c104tll c104tlr
noncomputable def c104trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c03800ce0c038f3f20003b300e0cfcb30f23c3cb00f20c0c800f20c3cb33f2
noncomputable def c104trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff00ffc00ffc033000fcc03f000cf03ce30f3b30ce3033830ce00f38c033
noncomputable def c104tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c104trl c104trr
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c104t⟩
theorem c104tll_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tll.values = true := by
  decide +kernel
theorem c104tlr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tlr.values = true := by
  decide +kernel
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212940) c104tll c104tlr (by decide +kernel) c104tll_closed c104tlr_closed
theorem c104trl_closed : every (GhostNGram.checkLocal c104M c104S 2) c104trl.values = true := by
  decide +kernel
theorem c104trr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104trr.values = true := by
  decide +kernel
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c104trl c104trr (by decide +kernel) c104trl_closed c104trr_closed
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 2) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 735517267
noncomputable def c105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4f0c03300313300fc00000c003c00c0c
noncomputable def c105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc00e0c380333ccb0f2c0c8c32cccb3f2
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c105t⟩
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tl.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tr.values = true := by
  decide +kernel
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 229837267
noncomputable def c106tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc330fc03030f0c03030c00000c003c00cc0
noncomputable def c106tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300d0c373313cc400d00c70310f333cc3f30331
noncomputable def c106tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c106tll c106tlr
noncomputable def c106trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fcb0f233cbcf20ccb33200cb03230c8f32
noncomputable def c106trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003300c3fecff8003ccf80fe00fb03e0cfb0fe
noncomputable def c106tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c106trl c106trr
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c106t⟩
theorem c106tll_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tll.values = true := by
  decide +kernel
theorem c106tlr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tlr.values = true := by
  decide +kernel
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c106tll c106tlr (by decide +kernel) c106tll_closed c106tlr_closed
theorem c106trl_closed : every (GhostNGram.checkLocal c106M c106S 1) c106trl.values = true := by
  decide +kernel
theorem c106trr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106trr.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c106trl c106trr (by decide +kernel) c106trl_closed c106trr_closed
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 549837267
noncomputable def c107tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc330fc03030f0c03030c00000c003c00cc0
noncomputable def c107tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300d0c373313cc400d00c70310f333cc3f30331
noncomputable def c107tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c107tll c107tlr
noncomputable def c107trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2ffc8cf2f3cb3f2ccc8f3200cb03230cb0f2
noncomputable def c107trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f3fe000f00303fb0fec0f833eccf83fe
noncomputable def c107tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c107trl c107trr
noncomputable def c107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c107tl c107tr
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c107t⟩
theorem c107tll_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tll.values = true := by
  decide +kernel
theorem c107tlr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tlr.values = true := by
  decide +kernel
theorem c107tl_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c107tll c107tlr (by decide +kernel) c107tll_closed c107tlr_closed
theorem c107trl_closed : every (GhostNGram.checkLocal c107M c107S 1) c107trl.values = true := by
  decide +kernel
theorem c107trr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107trr.values = true := by
  decide +kernel
theorem c107tr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c107trl c107trr (by decide +kernel) c107trl_closed c107trr_closed
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c107tl c107tr (by decide +kernel) c107tl_closed c107tr_closed
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 805837267
noncomputable def c108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c4031c0c4c31c330ccc0000c000333ccc
noncomputable def c108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3300cf03330cc03ec034c32f0cb03e
noncomputable def c108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c108tl c108tr
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c108t⟩
theorem c108tl_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tl.values = true := by
  decide +kernel
theorem c108tr_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tr.values = true := by
  decide +kernel
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c108tl c108tr (by decide +kernel) c108tl_closed c108tr_closed
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 1061837267
noncomputable def c109tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc330fc03030f0c03030c00000c003c00cc0
noncomputable def c109tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0373313cc400d00c70310f333cc3f30331
noncomputable def c109tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c109tll c109tlr
noncomputable def c109trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2ffc8cf2f3cb3f2ccc8f32cc3703230cb0f2
noncomputable def c109trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf3fe00cf03303fb0fec0f833eccf83fe
noncomputable def c109tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c109trl c109trr
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c109t⟩
theorem c109tll_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tll.values = true := by
  decide +kernel
theorem c109tlr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tlr.values = true := by
  decide +kernel
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c109tll c109tlr (by decide +kernel) c109tll_closed c109tlr_closed
theorem c109trl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109trl.values = true := by
  decide +kernel
theorem c109trr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109trr.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c109trl c109trr (by decide +kernel) c109trl_closed c109trr_closed
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 1189837267
noncomputable def c110tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc330fc03030f0c33003c00000c003c033c0
noncomputable def c110tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300d0c373313cc400d00c70310f333cc3f30331
noncomputable def c110tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c110tll c110tlr
noncomputable def c110trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2ffc8cf2f3cb3f23cc80f2c0c8c32cccb0f2
noncomputable def c110trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf3fe00cf03303fb0fec0f833eccf83fe
noncomputable def c110tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c110trl c110trr
noncomputable def c110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c110tl c110tr
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c110t⟩
theorem c110tll_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tll.values = true := by
  decide +kernel
theorem c110tlr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tlr.values = true := by
  decide +kernel
theorem c110tl_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c110tll c110tlr (by decide +kernel) c110tll_closed c110tlr_closed
theorem c110trl_closed : every (GhostNGram.checkLocal c110M c110S 1) c110trl.values = true := by
  decide +kernel
theorem c110trr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110trr.values = true := by
  decide +kernel
theorem c110tr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c110trl c110trr (by decide +kernel) c110trl_closed c110trr_closed
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c110tl c110tr (by decide +kernel) c110tl_closed c110tr_closed
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 101917267
noncomputable def c111tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0c0c3000ccf00fc0c0330c03300f000000c0003003c0
noncomputable def c111tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3100f433100c7031ccc43cccf330cc3c300cc3330fcc
noncomputable def c111tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c111tll c111tlr
noncomputable def c111trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf20fcb0f23cc80f233c8c320cc80320cf733dc0cb332
noncomputable def c111trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3330f3fec3f83fe030c33eccf803e3fcbff2c0f80fe
noncomputable def c111tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c111trl c111trr
noncomputable def c111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c111tl c111tr
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c111t⟩
theorem c111tll_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tll.values = true := by
  decide +kernel
theorem c111tlr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tlr.values = true := by
  decide +kernel
theorem c111tl_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c111tll c111tlr (by decide +kernel) c111tll_closed c111tlr_closed
theorem c111trl_closed : every (GhostNGram.checkLocal c111M c111S 1) c111trl.values = true := by
  decide +kernel
theorem c111trr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111trr.values = true := by
  decide +kernel
theorem c111tr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c111trl c111trr (by decide +kernel) c111trl_closed c111trr_closed
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c111tl c111tr (by decide +kernel) c111tl_closed c111tr_closed
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 421917267
noncomputable def c112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf80c33cc833d30c803e00c4cc003303000000c003c0003d
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c112t⟩
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  decide +kernel
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 485917267
noncomputable def c113tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3330f0c03330cc3300fc00000c003c00c0c
noncomputable def c113tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf4f3100f703dc0c4331cf30fcc00c7331
noncomputable def c113tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c113tll c113tlr
noncomputable def c113trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcbcf2cfc8ff23ccb0f2c0c8c32ccc8cf2
noncomputable def c113trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330f3fe030f0c303fb0fec0f833eccf83fe
noncomputable def c113tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c113trl c113trr
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c113t⟩
theorem c113tll_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tll.values = true := by
  decide +kernel
theorem c113tlr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tlr.values = true := by
  decide +kernel
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c113tll c113tlr (by decide +kernel) c113tll_closed c113tlr_closed
theorem c113trl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113trl.values = true := by
  decide +kernel
theorem c113trr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113trr.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c113trl c113trr (by decide +kernel) c113trl_closed c113trr_closed
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 549917267
noncomputable def c114tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc330fc03030f0c03030c00000c003c00cc0
noncomputable def c114tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d0cf73313cc403d00c70310f333cc3f30331
noncomputable def c114tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c114tll c114tlr
noncomputable def c114trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2ffc8cf2f3cb3f2ccc8f32c0c8c320ccb0f2
noncomputable def c114trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330f3fe030f0c303fb0fec0f833eccf83fe
noncomputable def c114tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c114trl c114trr
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c114t⟩
theorem c114tll_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tll.values = true := by
  decide +kernel
theorem c114tlr_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tlr.values = true := by
  decide +kernel
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c114tll c114tlr (by decide +kernel) c114tll_closed c114tlr_closed
theorem c114trl_closed : every (GhostNGram.checkLocal c114M c114S 1) c114trl.values = true := by
  decide +kernel
theorem c114trr_closed : every (GhostNGram.checkLocal c114M c114S 1) c114trr.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c114trl c114trr (by decide +kernel) c114trl_closed c114trr_closed
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 741917267
noncomputable def c115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4f0c03300313300fc00000c003c00c0c
noncomputable def c115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cfc803e0cf8f32c0c8c32cccb0f2
noncomputable def c115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c115tl c115tr
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c115t⟩
theorem c115tl_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tl.values = true := by
  decide +kernel
theorem c115tr_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tr.values = true := by
  decide +kernel
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c115tl c115tr (by decide +kernel) c115tl_closed c115tr_closed
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 1061917267
noncomputable def c116tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc330fc03030f0c33003c00000c003c033c0
noncomputable def c116tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f73313cc403d00c70310f333cc3f30331
noncomputable def c116tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c116tll c116tlr
noncomputable def c116trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2ffc8cf2f3cb3f2ccc8f32ccf703230cb0f2
noncomputable def c116trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cf3fe03cf0f303fb0fec0f833eccf83fe
noncomputable def c116tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c116trl c116trr
noncomputable def c116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c116tl c116tr
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c116t⟩
theorem c116tll_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tll.values = true := by
  decide +kernel
theorem c116tlr_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tlr.values = true := by
  decide +kernel
theorem c116tl_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c116tll c116tlr (by decide +kernel) c116tll_closed c116tlr_closed
theorem c116trl_closed : every (GhostNGram.checkLocal c116M c116S 1) c116trl.values = true := by
  decide +kernel
theorem c116trr_closed : every (GhostNGram.checkLocal c116M c116S 1) c116trr.values = true := by
  decide +kernel
theorem c116tr_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c116trl c116trr (by decide +kernel) c116trl_closed c116trr_closed
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c116tl c116tr (by decide +kernel) c116tl_closed c116tr_closed
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 1189917267
noncomputable def c117tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc330fc03030f0c33003c00000c003c033c0
noncomputable def c117tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d0cf73313cc403d00c70310f333cc3f30331
noncomputable def c117tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c117tll c117tlr
noncomputable def c117trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2ffcbcf20fcb3f23ccb0f2c0c8c32ccc8cf2
noncomputable def c117trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cf3fe03cf0f303fb0fec0f833eccf83fe
noncomputable def c117tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c117trl c117trr
noncomputable def c117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c117tl c117tr
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c117t⟩
theorem c117tll_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tll.values = true := by
  decide +kernel
theorem c117tlr_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tlr.values = true := by
  decide +kernel
theorem c117tl_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c117tll c117tlr (by decide +kernel) c117tll_closed c117tlr_closed
theorem c117trl_closed : every (GhostNGram.checkLocal c117M c117S 1) c117trl.values = true := by
  decide +kernel
theorem c117trr_closed : every (GhostNGram.checkLocal c117M c117S 1) c117trr.values = true := by
  decide +kernel
theorem c117tr_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c117trl c117trr (by decide +kernel) c117trl_closed c117trr_closed
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c117tl c117tr (by decide +kernel) c117tl_closed c117tr_closed
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 239381267
noncomputable def c118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c40cc0000cc0f3030cc
noncomputable def c118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0300f8c3e300f032cc34f0dfc34c32
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c118t⟩
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tl.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tr.values = true := by
  decide +kernel
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 239397267
noncomputable def c119t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc3200f8c0300c430d0000cc00333032
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c119t⟩
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  decide +kernel
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 239413267
noncomputable def c120tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3032330c80f0d000c4030d300c833c00ff0030c0000000c000f30000cc
noncomputable def c120tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0c3f03030f830030f00cc3f233fc8c0f230cc8cf32333c8003e
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c120t⟩
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 2) c120tl.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 2) c120tr.values = true := by
  decide +kernel
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 2) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 239421267
noncomputable def c121tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0c4030d000c40c310f0c40ccc0f33330c00000030c0003333ccc
noncomputable def c121tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc30f30c330cf83003cc00c003e300f83332300c830323ccc8033e
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c121t⟩
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 2) c121tl.values = true := by
  decide +kernel
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 2) c121tr.values = true := by
  decide +kernel
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 2) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 239453267
noncomputable def c122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03c0c8c3200f80310000cc0033033d
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c122t⟩
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  decide +kernel
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 239461267
noncomputable def c123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00fc3e300cc32fcf703200f833d33c7cf103300003303cc000c4f3d
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c123t⟩
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  decide +kernel
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 239477267
noncomputable def c124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300ccc300fb03230cb03e0cf4031c0c40cc0000cc0c33333d
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c124t⟩
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  decide +kernel
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 239501267
noncomputable def c125tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cf4fcf1ff3c4033d0033000310000030c0cc3000cf1
noncomputable def c125tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0c30c00f30033c30c333e0c0c8003ef00fbf33e
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c125t⟩
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tl.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tr.values = true := by
  decide +kernel
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 2) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 239517267
noncomputable def c126tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf8c33d300c830320033000310000030c0cc300033d
noncomputable def c126tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc3cc30c0cc30f30f300300cf8c33e0c00c30c3
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c126t⟩
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tl.values = true := by
  decide +kernel
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tr.values = true := by
  decide +kernel
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 2) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 1711365267
noncomputable def c127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc7031cf30ccc0f30fcc033000cc0300c00003000c3030cc
noncomputable def c127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300cc0f03f803ec0fb0fe33c8c32f0c8f310cc733100cbcf2
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c127t⟩
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tl.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tr.values = true := by
  decide +kernel
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 2991365267
noncomputable def c128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc70310f333cc3f3300c03330c000000c000330cc
noncomputable def c128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03303c03e03fb0fe30c8cf2ccc4f3100cbcf2
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c128t⟩
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tl.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tr.values = true := by
  decide +kernel
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 15791365267
noncomputable def c129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3031ff30031cf33ccc0f30fccc33300c03330c000000c00030ccc
noncomputable def c129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3fc3f8c03c0fbcf200f80fef0c803230c8f310cc7331fcc4cf2
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c129t⟩
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tl.values = true := by
  decide +kernel
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tr.values = true := by
  decide +kernel
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 17071365267
noncomputable def c130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x31c0c73cc33303cc3f3300c03330c000000c000330cc
noncomputable def c130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0330fc0fe00fb03ec3fbc3233c8032ccc4f3130cbcf2
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c130t⟩
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tl.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tr.values = true := by
  decide +kernel
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 751429267
noncomputable def c131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccc3200f80310003c000330c0d
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c131t⟩
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  decide +kernel
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 751493267
noncomputable def c132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccc3200f80310003c000330c3d
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c132t⟩
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  decide +kernel
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 1135413267
noncomputable def c133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330cc03e0cf8f3330c80cd0f340cc000030000c4f32
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c133t⟩
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  decide +kernel
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 1135453267
noncomputable def c134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30cc0fdc0c8c3203300310000cc0303033d
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c134t⟩
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  decide +kernel
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 6319365267
noncomputable def c135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33303c03e03fb03300c4c3200000cc0f30cf2
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c135t⟩
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  decide +kernel
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 2543365267
noncomputable def c136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x331c0c4c313f303cccf30031c33000c03300c00003000c300ccc
noncomputable def c136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cf30cc0fec3f8c0f00f8cf2f3c8c323cc4032f0cb03e
noncomputable def c136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c136tl c136tr
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c136t⟩
theorem c136tl_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tl.values = true := by
  decide +kernel
theorem c136tr_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tr.values = true := by
  decide +kernel
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c136tl c136tr (by decide +kernel) c136tl_closed c136tr_closed
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 767429267
noncomputable def c137tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc0c3cc30f00c3ff00300c0f0303cc03f30030c00000000c03c300f3c0
noncomputable def c137tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00c830320cc343f0d300c8003100cc43ccc0033030cc00f30030d
noncomputable def c137tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65292) c137tll c137tlr
noncomputable def c137trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3cbc3f2f03c830f2f33cbc33233cc83c32330cbcc3230ccbcf32
noncomputable def c137trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3cc03f3033f800f30c3ccc33e33cf80c3e000f8c03e330f800fe
noncomputable def c137tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249842) c137trl c137trr
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c137t⟩
theorem c137tll_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tll.values = true := by
  decide +kernel
theorem c137tlr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tlr.values = true := by
  decide +kernel
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65292) c137tll c137tlr (by decide +kernel) c137tll_closed c137tlr_closed
theorem c137trl_closed : every (GhostNGram.checkLocal c137M c137S 2) c137trl.values = true := by
  decide +kernel
theorem c137trr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137trr.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249842) c137trl c137trr (by decide +kernel) c137trl_closed c137trr_closed
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 2) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 767437267
noncomputable def c138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x34f0c03300313300fc00000c003c00c0c
noncomputable def c138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc03e0cf80333ccb0f2c0c8c32cccb3f2
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c138t⟩
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tl.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tr.values = true := by
  decide +kernel
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 767517267
noncomputable def c139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf40cc00c4c0c0000cc03f00f0c
noncomputable def c139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03e0cfb0f230cb3323ccb3f2
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c139t⟩
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tl.values = true := by
  decide +kernel
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tr.values = true := by
  decide +kernel
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 3845765287
noncomputable def c140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf30c8cf200380310cc40cc00000c00f30032
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c140t⟩
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  decide +kernel
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 3848965287
noncomputable def c141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf30c8cf200380310cc40cc00000c00f30032
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c141t⟩
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  decide +kernel
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 3983365287
noncomputable def c142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c00e30c8cf2000c0310cc40cc00000c00f30032
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c142t⟩
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  decide +kernel
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 4623365287
noncomputable def c143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc310cc4031cf30fccc0c70cc33330c000000c003303cc
noncomputable def c143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf00cc00fc03ccf2f3c8c323cc4032f0c800e
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c143t⟩
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tl.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tr.values = true := by
  decide +kernel
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 4687365287
noncomputable def c144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c00e30c8cf200cc0310cc40cc00000c00f30032
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c144t⟩
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  decide +kernel
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 4751365287
noncomputable def c145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff0cc00f00cccf20038c3300c80310cc40cc00000c00f30c32
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c145t⟩
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  decide +kernel
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 4943365287
noncomputable def c146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf10cc40f133c43cc00000c00330031
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00cf033003cc0e30c8cf2003bc0e
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c146t⟩
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tl.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 4639365287
noncomputable def c147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc310cc4031cf30fccc0c70cc33330c000000c003303cc
noncomputable def c147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33c00f00cf033c03ccf2f3c8c323cc4032f0c800e
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c147t⟩
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tl.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tr.values = true := by
  decide +kernel
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 4767365287
noncomputable def c148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff0cc00f00cccf20038c3300c80310cc40cc00000c00f30c32
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c148t⟩
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  decide +kernel
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 3877773287
noncomputable def c149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0cf33c803230c803e0cc43cc00c40c00000c00033000d
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c149t⟩
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  decide +kernel
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 3877781287
noncomputable def c150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0cf33c803230c803e0cc43cc00c40c00000c00033000d
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c150t⟩
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  decide +kernel
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 3877789287
noncomputable def c151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0cf33c803230c803e0cc43cc00c40c00000c00033000d
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c151t⟩
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  decide +kernel
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 3877813287
noncomputable def c152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0cf33c803230c803e0cc43cc00c40c00000c00033000d
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c152t⟩
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  decide +kernel
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 3877821287
noncomputable def c153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0cf33c803230c803e0cc43cc00c40c00000c00033000d
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c153t⟩
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  decide +kernel
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 3877829287
noncomputable def c154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0cf33c803230c803e0cc43cc00c40c00000c00033000d
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c154t⟩
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  decide +kernel
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 3877853287
noncomputable def c155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0cf33c803230c803e0cc43cc00c40c00000c00033003d
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c155t⟩
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  decide +kernel
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 3877861287
noncomputable def c156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c433100c73cc3f3303133300ccc3300c00000c00c3003cc
noncomputable def c156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33c00ff3c803ec03cc32f0cb03d3cc403d00c8cf2
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c156t⟩
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tl.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tr.values = true := by
  decide +kernel
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 3877869287
noncomputable def c157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0cf33c803230c803e0cc43cc00c40c00000c00033003d
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c157t⟩
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  decide +kernel
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 3877893287
noncomputable def c158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0cf33c803230c803e0cc43cc00c40c00000c00033003d
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c158t⟩
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  decide +kernel
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 3880965287
noncomputable def c159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c4c31cf30fcc00c70cc33330c000000c003303cc
noncomputable def c159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf00f800fc03fc3233c8032ccc4f3130cbcf2
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c159t⟩
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tl.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tr.values = true := by
  decide +kernel
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 3884165287
noncomputable def c160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf30c8cf200f80310cc40cc00000c00f30032
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c160t⟩
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  decide +kernel
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 3951365287
noncomputable def c161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303130c4fcc0f333cc00c40ccc3300c00003000c300ccc
noncomputable def c161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33c00f00f8c03c03fc3233c8032ccc4f3130cbcf2
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c161t⟩
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tl.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tr.values = true := by
  decide +kernel
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 4015365287
noncomputable def c162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30310cc73cc3f3003103330cc00000c0c3003cc
noncomputable def c162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cc03003c0cf33cbcf23cc403230c803e
noncomputable def c162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c162tl c162tr
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c162t⟩
theorem c162tl_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tl.values = true := by
  decide +kernel
theorem c162tr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tr.values = true := by
  decide +kernel
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c162tl c162tr (by decide +kernel) c162tl_closed c162tr_closed
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 4143365287
noncomputable def c163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc73313f30031c0c70cc0f330c000000c003333cc
noncomputable def c163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33f003300c00ff3c803e00c8c3233c8003
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c163t⟩
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tl.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tr.values = true := by
  decide +kernel
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 4271365287
noncomputable def c164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf300c00f00f8c3233c80030cc43cc00c400c00000c00330032
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c164t⟩
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  decide +kernel
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 4399365287
noncomputable def c165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c03e30c8cf2300c0310cc40cc00000c00f30032
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c165t⟩
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  decide +kernel
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 4463365287
noncomputable def c166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c03e30c8cf2300c0310cc40cc00000c00f30032
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c166t⟩
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  decide +kernel
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 4655365287
noncomputable def c167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c7c31ff333cc3f30031f3330cc33330c000000c003303cc
noncomputable def c167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cf003c03e30cf00f33c8c32f0cbf31ccc4f3100cbcf2
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c167t⟩
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tl.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tr.values = true := by
  decide +kernel
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 4719365287
noncomputable def c168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c4331cf30fcc00c70cc33330c000000c003303cc
noncomputable def c168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf30cc00fc03ccf2f3c8c323cc4032f0c803e
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c168t⟩
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tl.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tr.values = true := by
  decide +kernel
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 4783365287
noncomputable def c169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0cf30cccf200fbc3300c80310cc40cc00000c00f30c32
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c169t⟩
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  decide +kernel
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 4911365287
noncomputable def c170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c03e30c8cf230cc0310cc40cc00000c00f30032
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c170t⟩
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  decide +kernel
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 5103365287
noncomputable def c171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c03e30c8cf230cc0310cc40cc00000c00f30032
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c171t⟩
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  decide +kernel
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 5314565287
noncomputable def c172t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf30c8cf2000c0310cc40cc00000c00f30032
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c172t⟩
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  decide +kernel
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 5826629287
noncomputable def c173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0cf33c803230c80330cc43cc00c40c00000c00033000d
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c173t⟩
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  decide +kernel
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 5826709287
noncomputable def c174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033cff203c8cf200cc03d00c4331033000030003c00f30c32
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c174t⟩
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  decide +kernel
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 12616965287
noncomputable def c175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf00cf033303bcf130cbc0ec3c703103c70cc00000cc00c4cf1
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c175t⟩
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  decide +kernel
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 14210589287
noncomputable def c176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc70310f333cc3f30c0c03300c00000c00c3030cc
noncomputable def c176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0fff3cb00300fc03230c800dccc4f31c034cf2
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c176t⟩
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tl.values = true := by
  decide +kernel
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tr.values = true := by
  decide +kernel
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 14274589287
noncomputable def c177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc70310f333cc3f30c0c03300c00000c00c3030cc
noncomputable def c177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0fff3cb00300fc03230c800dccc4f31c034cf2
noncomputable def c177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c177tl c177tr
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c177t⟩
theorem c177tl_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tl.values = true := by
  decide +kernel
theorem c177tr_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tr.values = true := by
  decide +kernel
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c177tl c177tr (by decide +kernel) c177tl_closed c177tr_closed
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 14850589287
noncomputable def c178tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c4c313f303cccf30031c330c0c03300c00000c00c300ccc
noncomputable def c178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff00ffcf2c0cf03ff0c803230c800dccc4f31c034cf2
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c178t⟩
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tl.values = true := by
  decide +kernel
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tr.values = true := by
  decide +kernel
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 14914589287
noncomputable def c179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc70310f333cc3f30c0c03300c00000c00c3030cc
noncomputable def c179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0fff3cb03300fc03230c800dccc4f31c034cf2
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c179t⟩
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tl.values = true := by
  decide +kernel
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tr.values = true := by
  decide +kernel
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 14274597287
noncomputable def c180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30310cc4fcc0f333cc00c4c0c03300c00000c00c3030cc
noncomputable def c180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff000f00300fcc3233cb00d3cc400d00cbcf2
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c180t⟩
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tl.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tr.values = true := by
  decide +kernel
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 14146629287
noncomputable def c181tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30cc00030c0c3c000c00000c000c030c0
noncomputable def c181tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333100c70310cc73cc03330cc0f30fcc
noncomputable def c181tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c181tll c181tlr
noncomputable def c181trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c8c323cc8cf2cc34032003700d0c37032
noncomputable def c181trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff00fc33f03fc0c3c00c303cc0f0c3
noncomputable def c181tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c181trl c181trr
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c181t⟩
theorem c181tll_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tll.values = true := by
  decide +kernel
theorem c181tlr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tlr.values = true := by
  decide +kernel
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c181tll c181tlr (by decide +kernel) c181tll_closed c181tlr_closed
theorem c181trl_closed : every (GhostNGram.checkLocal c181M c181S 1) c181trl.values = true := by
  decide +kernel
theorem c181trr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181trr.values = true := by
  decide +kernel
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c181trl c181trr (by decide +kernel) c181trl_closed c181trr_closed
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 14210629287
noncomputable def c182tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2f49000048900000008a0400069e2281bc2e016a8f2f0be9eb834042e016a8f217a0b4fc48bd24001e090000000b8140001a7ae05250b80001000000000040010b800010000002d3c40010be9eb834
noncomputable def c182tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x85e02d3eebe17a000296b00200002ebe1768b4f5e2a4a00002e7c0080b4fbaf00000169f08002800058a000a2d3d62a9280002d5dbc2fa7e1b440080002d5da4920000e0af49005a7c2
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 71917602513) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xb42d3c0010000), (unpackWindows 8 3 5 0xbc2e085e17a5e9285e149400080000), c182t⟩
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tl.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tr.values = true := by
  decide +kernel
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 2) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 71917602513) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 14274629287
noncomputable def c183tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc4033100f3033ccccf30300ccc03000c00000030003030000cc
noncomputable def c183tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff303fcf0f23000c003fc00c83032cccc4000d000c830f2
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c183t⟩
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 2) c183tl.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 2) c183tr.values = true := by
  decide +kernel
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 2) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 14338629287
noncomputable def c184tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3300c0c3c300c00000c003c030c0
noncomputable def c184tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd0cc73313cc40310f333cc3f33031
noncomputable def c184tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c184tll c184tlr
noncomputable def c184trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cc8cf2f3cb0320c3730d00c8c32
noncomputable def c184trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc33f03ff0c30c0f303030c03f
noncomputable def c184tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c184trl c184trr
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c184t⟩
theorem c184tll_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tll.values = true := by
  decide +kernel
theorem c184tlr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tlr.values = true := by
  decide +kernel
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c184tll c184tlr (by decide +kernel) c184tll_closed c184tlr_closed
theorem c184trl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184trl.values = true := by
  decide +kernel
theorem c184trr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184trr.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c184trl c184trr (by decide +kernel) c184trl_closed c184trr_closed
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 14466629287
noncomputable def c185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffc00c03f30c800d00c8cf200c40cc0f300c00000c003030331
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c185t⟩
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  decide +kernel
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 14530629287
noncomputable def c186tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc330c0c3c300cc03030c00000c003c00cc0
noncomputable def c186tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3130c4331ccc40310f333cc3f33031
noncomputable def c186tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c186tll c186tlr
noncomputable def c186trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbc323ccbf3200cb032c03430dcc34c32
noncomputable def c186trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff0cff33f03fc03fc00f303c30f03f
noncomputable def c186tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c186trl c186trr
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c186t⟩
theorem c186tll_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tll.values = true := by
  decide +kernel
theorem c186tlr_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tlr.values = true := by
  decide +kernel
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c186tll c186tlr (by decide +kernel) c186tll_closed c186tlr_closed
theorem c186trl_closed : every (GhostNGram.checkLocal c186M c186S 1) c186trl.values = true := by
  decide +kernel
theorem c186trr_closed : every (GhostNGram.checkLocal c186M c186S 1) c186trr.values = true := by
  decide +kernel
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c186trl c186trr (by decide +kernel) c186trl_closed c186trr_closed
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 14594629287
noncomputable def c187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffc00c03f30c800d00c8cf200c40cc0f300c00000c003030331
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c187t⟩
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  decide +kernel
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 14658629287
noncomputable def c188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc0300fccf200c8c32c00c3310f30031303000030000c0033000d
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c188t⟩
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  decide +kernel
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part062
