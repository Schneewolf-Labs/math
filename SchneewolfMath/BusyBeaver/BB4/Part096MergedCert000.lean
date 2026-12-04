import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part096
noncomputable def c0M : Machine 4 := unpackMachine4 21184352777
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc0c200340cd0f080fc03040f000c0c3000f03c1
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 4864352777
noncomputable def c1t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc00f03080cd00083c20f04001030403c00c00f003f000d
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1t⟩
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  decide +kernel
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 15104352777
noncomputable def c2t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc0c200340cd0f080fc03040f000c0c3000f03c1
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2t⟩
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  decide +kernel
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 17664352777
noncomputable def c3tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf0700103070c100f00fc00c00f0c3c30fc
noncomputable def c3tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc3c2cf08fc230080c200340cdc3370c2
noncomputable def c3t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c3tl c3tr
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3t⟩
theorem c3tl_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tl.values = true := by
  decide +kernel
theorem c3tr_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tr.values = true := by
  decide +kernel
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c3tl c3tr (by decide +kernel) c3tl_closed c3tr_closed
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 18944352777
noncomputable def c4t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3300fc3c203340c200cc0c10f0403c00c00f003f000d
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c4t⟩
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  decide +kernel
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 797208777
noncomputable def c5tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f70c13307cc1c0f0c3c00c0c3000f00c1
noncomputable def c5tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fccf0ce0ccf333330bcc2c3f40c2c3080ce
noncomputable def c5t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c5tl c5tr
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5t⟩
theorem c5tl_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tl.values = true := by
  decide +kernel
theorem c5tr_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tr.values = true := by
  decide +kernel
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c5tl c5tr (by decide +kernel) c5tl_closed c5tr_closed
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 861208777
noncomputable def c6tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f403dc0f40fd30f00c100c0c3000f30c1
noncomputable def c6tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333ccc0cec308cc2f30b0ce
noncomputable def c6t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c6tl c6tr
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6t⟩
theorem c6tl_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tl.values = true := by
  decide +kernel
theorem c6tr_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tr.values = true := by
  decide +kernel
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c6tl c6tr (by decide +kernel) c6tl_closed c6tr_closed
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 573232777
noncomputable def c7t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3030803e300c03d00c003c0304302
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c7t⟩
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  decide +kernel
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 2304432777
noncomputable def c8tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf40c1c304cc1c0f00fc00c303000f30fc
noncomputable def c8tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303f3c23f08c33c308cc203f70fd03083c2
noncomputable def c8t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c8tl c8tr
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c8t⟩
theorem c8tl_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tl.values = true := by
  decide +kernel
theorem c8tr_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tr.values = true := by
  decide +kernel
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c8tl c8tr (by decide +kernel) c8tl_closed c8tr_closed
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 3584432777
noncomputable def c9tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40c1c3070fc00c003c03f3001
noncomputable def c9tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cfc230cc3c2c3f40c2c30b3c2
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c9t⟩
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tl.values = true := by
  decide +kernel
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tr.values = true := by
  decide +kernel
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 4864432777
noncomputable def c10tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c100f70fc00c003c03f0001
noncomputable def c10tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cfc230cc3c2c0080c2c30b3c2
noncomputable def c10t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c10tl c10tr
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c10t⟩
theorem c10tl_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tl.values = true := by
  decide +kernel
theorem c10tr_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tr.values = true := by
  decide +kernel
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c10tl c10tr (by decide +kernel) c10tl_closed c10tr_closed
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 6144432777
noncomputable def c11tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf40fdcf070c10f04fc1c3f003c03f30f000c00f033c00c1
noncomputable def c11tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f333cc3300cf033c03c3c2cf080c20ff73fdc308fc2
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c11t⟩
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tl.values = true := by
  decide +kernel
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tr.values = true := by
  decide +kernel
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 15104432777
noncomputable def c12t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f0f0bcfd0308c3303f40c100f403c00c3c3003f0cfd
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c12t⟩
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  decide +kernel
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 16384432777
noncomputable def c13tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30403d03070c133040fcc3f003c00c3030c0f3c01
noncomputable def c13tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc3fcf08fc2ff08cc2f3080c203f70fdc3083c2
noncomputable def c13t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c13tl c13tr
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c13t⟩
theorem c13tl_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tl.values = true := by
  decide +kernel
theorem c13tr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tr.values = true := by
  decide +kernel
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c13tl c13tr (by decide +kernel) c13tl_closed c13tr_closed
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 17664432777
noncomputable def c14tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c100f70fc00c003c03f3001
noncomputable def c14tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f3f0bfc230cc3c2f0080c2c30b3c2
noncomputable def c14t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c14tl c14tr
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c14t⟩
theorem c14tl_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tl.values = true := by
  decide +kernel
theorem c14tr_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tr.values = true := by
  decide +kernel
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c14tl c14tr (by decide +kernel) c14tl_closed c14tr_closed
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 1171632777
noncomputable def c15t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330cc0ce0f38f330cf40c100f403c00c03300cf00c2
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c15t⟩
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  decide +kernel
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 1178032777
noncomputable def c16t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c2033803d00c003c0304302
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c16t⟩
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  decide +kernel
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 1181232777
noncomputable def c17t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff30ccc3ce30ccf33030803d0cf433c00c003c03040ce
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c17t⟩
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  decide +kernel
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 11456432777
noncomputable def c18t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0c230cc03d00c003c0304302
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c18t⟩
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  decide +kernel
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 717344777
noncomputable def c19t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c080c200380c100c0c3000f00cd
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c19t⟩
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  decide +kernel
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 3597280777
noncomputable def c20t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003c00e03083c20338001030403c00c00f003f03c1
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c20t⟩
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  decide +kernel
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 16397280777
noncomputable def c21tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc10f040c1c3f0c01c30403cc0f00f000c3030c3c00fc
noncomputable def c21tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc0ce003b00ec3383c2cf0b0c23f040c23308fc2
noncomputable def c21t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c21tl c21tr
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c21t⟩
theorem c21tl_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tl.values = true := by
  decide +kernel
theorem c21tr_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tr.values = true := by
  decide +kernel
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c21tl c21tr (by decide +kernel) c21tl_closed c21tr_closed
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 17677280777
noncomputable def c22tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f04002c3043c1cf040fcc3f30f000c00f000f00c1
noncomputable def c22tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc00e033b0ce0f0b3c230080c2c308fc2
noncomputable def c22t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c22tl c22tr
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c22t⟩
theorem c22tl_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tl.values = true := by
  decide +kernel
theorem c22tr_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tr.values = true := by
  decide +kernel
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c22tl c22tr (by decide +kernel) c22tl_closed c22tr_closed
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 18957280777
noncomputable def c23t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3300fc0ce0f0800e00cc0c10f0403c00c00f003f00c2
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c23t⟩
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  decide +kernel
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 803752777
noncomputable def c24tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc334cc1f3040cdc0f00c100c0c3000f30c1
noncomputable def c24tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333ccc03ec308cc2f30b03e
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
noncomputable def c25M : Machine 4 := unpackMachine4 867752777
noncomputable def c25tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3080cdc3340c100c0c3000f30c1
noncomputable def c25tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3333ccf03e330bcc200f8333
noncomputable def c25t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c25tl c25tr
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c25t⟩
theorem c25tl_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tl.values = true := by
  decide +kernel
theorem c25tr_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tr.values = true := by
  decide +kernel
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c25tl c25tr (by decide +kernel) c25tl_closed c25tr_closed
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 867832777
noncomputable def c26t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0c200f8cfef0f00c100c0c3000f00fd
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c26t⟩
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  decide +kernel
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 3629280777
noncomputable def c27tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3080c1c3070fc00c003c03f3001
noncomputable def c27tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f0fe30cc03e0f0b3c23f080fe
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c27t⟩
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tl.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tr.values = true := by
  decide +kernel
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 16429280777
noncomputable def c28tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3040c203070c133040fcc3f003c00c3030c0f3c01
noncomputable def c28tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc3fc0f80fec3f8fc2ff083c2330bcc2cf0803e
noncomputable def c28t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c28tl c28tr
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c28t⟩
theorem c28tl_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tl.values = true := by
  decide +kernel
theorem c28tr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tr.values = true := by
  decide +kernel
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c28tl c28tr (by decide +kernel) c28tl_closed c28tr_closed
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 1133328777
noncomputable def c29t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330cc03e0cf8f330f340c1033403c00c03300cf00c2
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c29t⟩
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  decide +kernel
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 1133344777
noncomputable def c30t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c200f80cd00c003c0304302
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c30t⟩
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  decide +kernel
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 1133352777
noncomputable def c31t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff30ccc33e30ccf3303080cd0f3433c00c003c030403e
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c31t⟩
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  decide +kernel
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 4544688777
noncomputable def c32t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c030f03308000200308003303304033c003040330000c03030000f000cd
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c32t⟩
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 2) c32t.values = true := by
  decide +kernel
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 4871040777
noncomputable def c33t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0cf00380c20f080330f04001030403c00c00f003f0002
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c33t⟩
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  decide +kernel
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 4903040777
noncomputable def c34tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf073c1c304c010304cc103f003cc0f00f000c3030c3c30fc
noncomputable def c34tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33c00f00f8033c03c3c2cf0b0c200080c23308fc2
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c34t⟩
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tl.values = true := by
  decide +kernel
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tr.values = true := by
  decide +kernel
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 4909440777
noncomputable def c35t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0cf00cc3c200f8c3300080c10f0403c00c00f003f00c2
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c35t⟩
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  decide +kernel
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 5824696777
noncomputable def c36t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0cf0f080cd030803303040fc0c040f000c0c3000f03c1
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c36t⟩
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  decide +kernel
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 5824768777
noncomputable def c37t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf003c0cf0f080fd030803303040fc0ff03f000c0c3000f03c1
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c37t⟩
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  decide +kernel
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 5824776777
noncomputable def c38t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf03083c200cc0c10f0403c00c0c3003f00fd
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c38t⟩
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  decide +kernel
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 5824784777
noncomputable def c39t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3c200cc00f03040fd00c0c3000f00c2
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c39t⟩
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  decide +kernel
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 10944688777
noncomputable def c40tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0ff000f0f3000c0c300cc0cf0
noncomputable def c40tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c333003c0c203343cd0008033
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c40t⟩
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tl.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tr.values = true := by
  decide +kernel
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 14080688777
noncomputable def c41t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f0f340c103340c200f0cf03fc033000c0c303cc033c
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c41t⟩
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  decide +kernel
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 14144704777
noncomputable def c42t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c080c2030c0c100c0c3000f00cd
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c42t⟩
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  decide +kernel
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 14208704777
noncomputable def c43t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc300fc0c20008302000c0c1003403c00c0c3000040cd
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c43t⟩
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  decide +kernel
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 14336704777
noncomputable def c44t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c080c2030c0c100c0c3000f00cd
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c44t⟩
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  decide +kernel
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 14464704777
noncomputable def c45tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0ff000f0f3000c0c300cc0cf0
noncomputable def c45tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc3c300fc0c203343cd0c080c3
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c45t⟩
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tl.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tr.values = true := by
  decide +kernel
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 14208712777
noncomputable def c46t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c20c0c0c100c0c3000f00cd
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c46t⟩
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  decide +kernel
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 14272712777
noncomputable def c47t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c20c0c0c100c0c3000f00cd
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c47t⟩
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  decide +kernel
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 14336712777
noncomputable def c48t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0308303030c0c100c0c3000f00cd
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c48t⟩
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  decide +kernel
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 14464712777
noncomputable def c49t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f03080cd0f343030cf0ff000f0f3000c0c3033c00c1
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c49t⟩
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  decide +kernel
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 14528712777
noncomputable def c50t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc30300fc3cd03040cd030833c3fc003c3cc003030c033033c0001
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c50t⟩
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  decide +kernel
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 14848712777
noncomputable def c51tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc334cc1f3040cdc0f00c100c0c3000f30c1
noncomputable def c51tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3ccff3300fc333c308cc2f30b333
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c51t⟩
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tl.values = true := by
  decide +kernel
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tr.values = true := by
  decide +kernel
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 14912712777
noncomputable def c52tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3080cdc3340c100c0c3000f30c1
noncomputable def c52tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fff3300ff333330bcc20cccf33
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c52t⟩
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tl.values = true := by
  decide +kernel
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tr.values = true := by
  decide +kernel
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 15168712777
noncomputable def c53t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f03080cd0f343330cf0ff000f0f3000c0c3033c00c1
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c53t⟩
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  decide +kernel
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 15232712777
noncomputable def c54t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f03080cd0f343330cf0ff000f0f3000c0c3033c00c1
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c54t⟩
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  decide +kernel
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 14464792777
noncomputable def c55t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f0f0c03f0ff40c103f40c200f0cf03fc033000c0c303cc033c
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c55t⟩
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  decide +kernel
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 17024688777
noncomputable def c56tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc103340c10cf333cc304f3000f033000c0c30ccc303c
noncomputable def c56tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff33fc30c03fc0fccc2c00c0c23008f02c30b303
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c56t⟩
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tl.values = true := by
  decide +kernel
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tr.values = true := by
  decide +kernel
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 17024704777
noncomputable def c57tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3370cdc30733c0304cc1c0f0f3000f033000c0c30ccc033c
noncomputable def c57tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff33f00fc0c3c30f03fc00f0c23308f020c0b302030b303
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c57t⟩
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tl.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tr.values = true := by
  decide +kernel
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 17024712777
noncomputable def c58tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcdc3370c1ccf00c1330403cc0f0c3000c30303cc033c
noncomputable def c58tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccfc03f3c0f0c3c0ff0030c0f0c23c080c2330b303
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c58t⟩
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tl.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tr.values = true := by
  decide +kernel
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 17344688777
noncomputable def c59tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3334cccd003040cc1303373330000f00330000c330300ccc0033c
noncomputable def c59tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcc33f300cc003f300fc0cc20f30830c2cc00800c2cc30b3cc2
noncomputable def c59t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c59tl c59tr
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c59t⟩
theorem c59tl_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tl.values = true := by
  decide +kernel
theorem c59tr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tr.values = true := by
  decide +kernel
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 2) c59t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c59tl c59tr (by decide +kernel) c59tl_closed c59tr_closed
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 17664656777
noncomputable def c60t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cc03f0f34c0203080c1003403c00c0cf000040cd
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c60t⟩
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  decide +kernel
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 17664736777
noncomputable def c61tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d33f4cc103070c1f30403cc0f0cf000c3030f3c3c01
noncomputable def c61tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03f330bcc2c0ccc020308ffd0ff73fdfff70c2
noncomputable def c61t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c61tl c61tr
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c61t⟩
theorem c61tl_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tl.values = true := by
  decide +kernel
theorem c61tr_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tr.values = true := by
  decide +kernel
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c61tl c61tr (by decide +kernel) c61tl_closed c61tr_closed
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 17875840777
noncomputable def c62tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0e3f08c0ec308f020308cc2c30733c030703c00c003c0cf0c02
noncomputable def c62tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ffccff03f0cff0ff3fcccf3cfcf3333f3b033c3cc03f
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c62t⟩
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tl.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tr.values = true := by
  decide +kernel
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 17891840777
noncomputable def c63t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0ffccfec0cccf30304c0200c003cf0f00c2
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c63t⟩
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  decide +kernel
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 17907840777
noncomputable def c64t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc03f03ff03333f8ffe33cc3c230080c20ff003000f00fc0304c3e
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c64t⟩
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  decide +kernel
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 18368768777
noncomputable def c65t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff00fcc3f300c0c20f0bc0300f40c10f0403c00c00f003f0c3d
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c65t⟩
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  decide +kernel
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 18483840777
noncomputable def c66t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff00fcc3f300c03e30fbc0303080c10f0403c00c00f003f03c2
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c66t⟩
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  decide +kernel
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 18624776777
noncomputable def c67tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffd33f7cfd0ff43fc030403c00c3c3003f03c1
noncomputable def c67tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0ffc330f08c3300fc0ff
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c67t⟩
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tl.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tr.values = true := by
  decide +kernel
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 18624792777
noncomputable def c68t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff00ffc3ff3fcc33f3f40c20304030f0c003c33f7c33
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c68t⟩
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  decide +kernel
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 18954240777
noncomputable def c69tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc203043c100080fc00c00f000f0cfc
noncomputable def c69tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0cc03f30fc03300380ce0f38c33
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c69t⟩
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tl.values = true := by
  decide +kernel
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tr.values = true := by
  decide +kernel
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 18963840777
noncomputable def c70tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff00fc33f3cfc0cf0f3c00c033000f3f3c
noncomputable def c70tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfce333bcce0f383c2fff00c103080ce
noncomputable def c70tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c70tll c70tlr
noncomputable def c70trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcff3ffcc03ffccccf330cfc333ccfcf3
noncomputable def c70trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0cfcf3ffcfccff
noncomputable def c70tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c70trl c70trr
noncomputable def c70t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c70tl c70tr
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c70t⟩
theorem c70tll_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tll.values = true := by
  decide +kernel
theorem c70tlr_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tlr.values = true := by
  decide +kernel
theorem c70tl_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c70tll c70tlr (by decide +kernel) c70tll_closed c70tlr_closed
theorem c70trl_closed : every (GhostNGram.checkLocal c70M c70S 1) c70trl.values = true := by
  decide +kernel
theorem c70trr_closed : every (GhostNGram.checkLocal c70M c70S 1) c70trr.values = true := by
  decide +kernel
theorem c70tr_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c70trl c70trr (by decide +kernel) c70trl_closed c70trr_closed
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c70tl c70tr (by decide +kernel) c70tl_closed c70tr_closed
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 18970240777
noncomputable def c71tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00c1f3f03fc3ff033c03f03f000c00f000f0cfc
noncomputable def c71tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf38fce0c38f0efc3800e30380c200083020f0bc0e
noncomputable def c71tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c71tll c71tlr
noncomputable def c71trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff333cfcf30fccf33fccfc3300ccc330ccc0f3
noncomputable def c71trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3cfff3f30ffc3f0cfc0ff
noncomputable def c71tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c71trl c71trr
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c71t⟩
theorem c71tll_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tll.values = true := by
  decide +kernel
theorem c71tlr_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tlr.values = true := by
  decide +kernel
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c71tll c71tlr (by decide +kernel) c71tll_closed c71tlr_closed
theorem c71trl_closed : every (GhostNGram.checkLocal c71M c71S 1) c71trl.values = true := by
  decide +kernel
theorem c71trr_closed : every (GhostNGram.checkLocal c71M c71S 1) c71trr.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c71trl c71trr (by decide +kernel) c71trl_closed c71trr_closed
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 18973440777
noncomputable def c72tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff033c00c00f000f00fc
noncomputable def c72tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c333f3bfce30cc3c203043c103083ce
noncomputable def c72tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c72tll c72tlr
noncomputable def c72trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fffcc03f30ffcf33ccff3333ccff3
noncomputable def c72trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c72tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c72trl c72trr
noncomputable def c72t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c72tl c72tr
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c72t⟩
theorem c72tll_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tll.values = true := by
  decide +kernel
theorem c72tlr_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tlr.values = true := by
  decide +kernel
theorem c72tl_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c72tll c72tlr (by decide +kernel) c72tll_closed c72tlr_closed
theorem c72trl_closed : every (GhostNGram.checkLocal c72M c72S 1) c72trl.values = true := by
  decide +kernel
theorem c72trr_closed : every (GhostNGram.checkLocal c72M c72S 1) c72trr.values = true := by
  decide +kernel
theorem c72tr_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c72trl c72trr (by decide +kernel) c72trl_closed c72trr_closed
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c72tl c72tr (by decide +kernel) c72tl_closed c72tr_closed
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 18995840777
noncomputable def c73tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc20f080c13ff3ffc0f04cfcf3f003c00c03f003f03fc
noncomputable def c73tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc03f30fcc333ffbffef0cfc3f
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c73t⟩
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tl.values = true := by
  decide +kernel
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tr.values = true := by
  decide +kernel
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 19005440777
noncomputable def c74tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe3ff80c203043c10f08cfcf3f003c00c03f003f03fc
noncomputable def c74tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fc3f330cfc3300fc0ff
noncomputable def c74t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c74tl c74tr
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c74t⟩
theorem c74tl_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tl.values = true := by
  decide +kernel
theorem c74tr_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tr.values = true := by
  decide +kernel
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c74tl c74tr (by decide +kernel) c74tl_closed c74tr_closed
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 19008688777
noncomputable def c75t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f33ccc333cccff30f340c1033403c00c03300cf00c2
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c75t⟩
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  decide +kernel
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 19091840777
noncomputable def c76t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f33ccc333cccff303380c1030803c00c03300cf03ce
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c76t⟩
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  decide +kernel
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 19123840777
noncomputable def c77tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fbcfe0f083c103080fefff03fc3ff003c00c03f003f00c1
noncomputable def c77tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc03f30fcc333ffbffef0cfc3f
noncomputable def c77t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c77tl c77tr
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c77t⟩
theorem c77tl_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tl.values = true := by
  decide +kernel
theorem c77tr_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tr.values = true := by
  decide +kernel
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c77tl c77tr (by decide +kernel) c77tl_closed c77tr_closed
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 25050240777
noncomputable def c78t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03080ce03cc0c100c003c30f0302
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c78t⟩
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  decide +kernel
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 2817440777
noncomputable def c79t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c303030c0c100c003c00040c2
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c79t⟩
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  decide +kernel
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 4097440777
noncomputable def c80t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf000c303030c00200c003c03040c2
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c80t⟩
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  decide +kernel
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 14337448777
noncomputable def c81t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0308303030c0c100c0c3000f00cd
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c81t⟩
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  decide +kernel
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 14337456777
noncomputable def c82t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc300fc0cd030830300040c100c0c3000f000d
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c82t⟩
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  decide +kernel
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 14337472777
noncomputable def c83t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0308303030c0c100c0c3000f00cd
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c83t⟩
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  decide +kernel
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 14337488777
noncomputable def c84tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf000c10ffc0003c00cf030f00f3c00330000c0303003cc033f0
noncomputable def c84tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f03cfc00c30330c003f003080cc20033403cd03f340303
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c84t⟩
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tl.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tr.values = true := by
  decide +kernel
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 2) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 14337504777
noncomputable def c85t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3000fc00c20300c03030030400cd000c03030000f00302
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c85t⟩
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 2) c85t.values = true := by
  decide +kernel
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 14337512777
noncomputable def c86t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0308303030c0c100c0c3000f00cd
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c86t⟩
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  decide +kernel
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 14337536777
noncomputable def c87tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f40fdf3040c13304c3dc0f3cf000f0c3000c303033c3c01
noncomputable def c87tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc03f0c0c0c30cfc0c23308ffdf3f43fdfff7cc2
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c87t⟩
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tl.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tr.values = true := by
  decide +kernel
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 14337552777
noncomputable def c88t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f030c0c20c0c03f33f40c103f7c3000c0c3000f3cfd
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c88t⟩
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  decide +kernel
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 15617440777
noncomputable def c89t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfc3030308cc2030cc01030403c00c3030c0f0cc1
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c89t⟩
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  decide +kernel
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 16897440777
noncomputable def c90t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc303030cc0200c003c03040c2
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c90t⟩
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  decide +kernel
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 3265472777
noncomputable def c91t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0cf00cc3cd030833300340010304cf000c0c3000f00cd
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c91t⟩
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  decide +kernel
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 5825472777
noncomputable def c92t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf03080330ccc0c10334cf000c0c3000f03cd
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c92t⟩
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  decide +kernel
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 16065472777
noncomputable def c93tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3370cd33040c1c304c0dc0f3cf000f0c3000c303033c0c01
noncomputable def c93tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff0cfcf3300ff33f0ccccc2c0cc0c2cf34fcdc30b333
noncomputable def c93t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c93tl c93tr
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c93t⟩
theorem c93tl_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tl.values = true := by
  decide +kernel
theorem c93tr_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tr.values = true := by
  decide +kernel
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c93tl c93tr (by decide +kernel) c93tl_closed c93tr_closed
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 18625472777
noncomputable def c94tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf34fcd3337ccd0f3403c0304cf000c3c30f3c30c1
noncomputable def c94tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0fffccf03f30fc333ccccc33030b0c2f0ccf33
noncomputable def c94t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c94tl c94tr
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c94t⟩
theorem c94tl_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tl.values = true := by
  decide +kernel
theorem c94tr_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tr.values = true := by
  decide +kernel
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c94tl c94tr (by decide +kernel) c94tl_closed c94tr_closed
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 3265552777
noncomputable def c95tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fdc30703d33f403cc004cf000c3c30f3c00c1
noncomputable def c95tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf3ccff33f03cc330ccc0c23ff7ffdc30b333
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c95t⟩
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tl.values = true := by
  decide +kernel
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tr.values = true := by
  decide +kernel
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 5825552777
noncomputable def c96tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff4ffd03f70fd0ff403c0304cf000c0c30f3c30c1
noncomputable def c96tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccffccf00f303c333cccc033030b0c2c0ccf33
noncomputable def c96t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c96tl c96tr
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c96t⟩
theorem c96tl_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tl.values = true := by
  decide +kernel
theorem c96tr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tr.values = true := by
  decide +kernel
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c96tl c96tr (by decide +kernel) c96tl_closed c96tr_closed
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 16065552777
noncomputable def c97tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f4cfd0304cc1f30403cc0f3c3000c303033c3c01
noncomputable def c97tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3f33ffc3f0cfcf3ff30bc330ff40c23308333
noncomputable def c97t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c97tl c97tr
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c97t⟩
theorem c97tl_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tl.values = true := by
  decide +kernel
theorem c97tr_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tr.values = true := by
  decide +kernel
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c97tl c97tr (by decide +kernel) c97tl_closed c97tr_closed
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 18625552777
noncomputable def c98t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33ffc330ff40c20ccc0c133f4cf000c3c3000f3cfd
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c98t⟩
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  decide +kernel
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 5889464777
noncomputable def c99tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc2c308c0d3307cc1c00bc01030403c00c3030c0f30c1
noncomputable def c99tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c30f03cf0f3cc3f3333ccfc33f308c330ccff33
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c99t⟩
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tl.values = true := by
  decide +kernel
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tr.values = true := by
  decide +kernel
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 5889488777
noncomputable def c100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30c3c0c233083330304cc100c003cc0f0c0d
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c100t⟩
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  decide +kernel
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 5889544777
noncomputable def c101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc308cc2f00bcc130f40c2c304c01030403c00c3030c0f0cc1
noncomputable def c101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c30f303fc0fcc3ff3303cf333c0cc3333ccf0f3
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c101t⟩
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tl.values = true := by
  decide +kernel
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tr.values = true := by
  decide +kernel
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 5889568777
noncomputable def c102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f073fc0304cc103f30fc00c003cc0f03fc
noncomputable def c102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c33303cc3f333083c233f4ffd0308fc2
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c102t⟩
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tl.values = true := by
  decide +kernel
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tr.values = true := by
  decide +kernel
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 8449440777
noncomputable def c103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330c3ccc10308cc20cf333c00c003cc0f00c1
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c103t⟩
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  decide +kernel
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 9729440777
noncomputable def c104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330c3c0c20304cc1330833cccf003c00c0330c0f0001
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c104t⟩
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  decide +kernel
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 11009440777
noncomputable def c105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fccff303c0cf333cc3c33f000c3030ccc003c
noncomputable def c105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330c3ccc23f080333f040023c040c133040c2
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c105t⟩
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tl.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tr.values = true := by
  decide +kernel
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 14849488777
noncomputable def c106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fcc0f033cccf0ff000c033033c003c
noncomputable def c106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3308fc20ccc3cd0304cc13f040c2
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c106t⟩
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tl.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tr.values = true := by
  decide +kernel
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 14849504777
noncomputable def c107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fccff033c00f303cccf0cf0cfc333000c3030c3c0ff0
noncomputable def c107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc33f3308fc200cc3cd0c08cc13c040c13f040c2
noncomputable def c107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c107tl c107tr
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c107t⟩
theorem c107tl_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tl.values = true := by
  decide +kernel
theorem c107tr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tr.values = true := by
  decide +kernel
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c107tl c107tr (by decide +kernel) c107tl_closed c107tr_closed
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 14849568777
noncomputable def c108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff00fcc3f03fc3fc003c00c0cf00fc303c
noncomputable def c108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc3c23f083330ff40c233043c13f04cc2
noncomputable def c108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c108tl c108tr
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c108t⟩
theorem c108tl_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tl.values = true := by
  decide +kernel
theorem c108tr_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tr.values = true := by
  decide +kernel
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c108tl c108tr (by decide +kernel) c108tl_closed c108tr_closed
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 14849584777
noncomputable def c109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3070fccff003c00c0cf03fc303c
noncomputable def c109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcfc20ccccc23f043fd03083c2
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c109t⟩
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tl.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tr.values = true := by
  decide +kernel
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 18689464777
noncomputable def c110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc008cc1f307c0dc0f3c0100c303000f00c1
noncomputable def c110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffcf30cfcf3ff0cc333330bcc230cccf3
noncomputable def c110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c110tl c110tr
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c110t⟩
theorem c110tl_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tl.values = true := by
  decide +kernel
theorem c110tr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tr.values = true := by
  decide +kernel
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c110tl c110tr (by decide +kernel) c110tl_closed c110tr_closed
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 18689544777
noncomputable def c111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c020308cc1f307c3dc0f3c0100c303000f00c1
noncomputable def c111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f33cfcf3f30bc330cccc3f
noncomputable def c111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c111tl c111tr
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c111t⟩
theorem c111tl_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tl.values = true := by
  decide +kernel
theorem c111tr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tr.values = true := by
  decide +kernel
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c111tl c111tr (by decide +kernel) c111tl_closed c111tr_closed
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 21249440777
noncomputable def c112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff00fcc3f03fcc0f033c00c00f000f333c
noncomputable def c112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0f08fc20ccc0c233043c13f04cc2
noncomputable def c112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c112tl c112tr
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c112t⟩
theorem c112tl_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tl.values = true := by
  decide +kernel
theorem c112tr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tr.values = true := by
  decide +kernel
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c112tl c112tr (by decide +kernel) c112tl_closed c112tr_closed
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 22529440777
noncomputable def c113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330cfccc10308cc20cf333c00c003cc0f00c1
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c113t⟩
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  decide +kernel
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 23809440777
noncomputable def c114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330cfccc10308cc20cf333c00c003cc0f00c1
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c114t⟩
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  decide +kernel
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 25089488777
noncomputable def c115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc33f3308f0d0308333330733c030703c00c003c0cf0c0d
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c115t⟩
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  decide +kernel
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 25089568777
noncomputable def c116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33070fccff00c10cf333c00c003cc0f00fc
noncomputable def c116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3f0833303cccc230f4f3d03083c2
noncomputable def c116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c116tl c116tr
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c116t⟩
theorem c116tl_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tl.values = true := by
  decide +kernel
theorem c116tr_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tr.values = true := by
  decide +kernel
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c116tl c116tr (by decide +kernel) c116tl_closed c116tr_closed
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 5959840777
noncomputable def c117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc2030b0c233080c100c003cc0070c1
noncomputable def c117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c30fcc3c0f30ccf3333ccf0f3
noncomputable def c117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c117tl c117tr
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c117t⟩
theorem c117tl_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tl.values = true := by
  decide +kernel
theorem c117tr_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tr.values = true := by
  decide +kernel
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c117tl c117tr (by decide +kernel) c117tl_closed c117tr_closed
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 5991840777
noncomputable def c118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc308cc23307cc1030bc01030403c00c3030c0f30c1
noncomputable def c118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3f0f30c3f30f3ccff3330f8333cccc0f3
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c118t⟩
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tl.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tr.values = true := by
  decide +kernel
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 18759840777
noncomputable def c119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03b0c2330bcc203070c100c003cc0040c2
noncomputable def c119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfccf3ccccf33fccfcf3
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c119t⟩
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tl.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tr.values = true := by
  decide +kernel
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 18772640777
noncomputable def c120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cc33f033bc0efc38333030833c030403c00c033030f0cc2
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c120t⟩
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  decide +kernel
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 18791840777
noncomputable def c121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc20304cc1f30703c00c303000f3c01
noncomputable def c121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccf3f30bc3e0ccfcf3
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c121t⟩
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tl.values = true := by
  decide +kernel
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tr.values = true := by
  decide +kernel
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 18804640777
noncomputable def c122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x308ffc03043c103f0cfc00c03f000f03fc
noncomputable def c122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc33333ccff3f3f83fe0f08fc2f0fbffe
noncomputable def c122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c122tl c122tr
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c122t⟩
theorem c122tl_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tl.values = true := by
  decide +kernel
theorem c122tr_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tr.values = true := by
  decide +kernel
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c122tl c122tr (by decide +kernel) c122tl_closed c122tr_closed
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 3457440777
noncomputable def c123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfc0ffccf3333ccccf3c30b0c1030b00100c003c0304333
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c123t⟩
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  decide +kernel
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 4737440777
noncomputable def c124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fc330ccccf3c0080c200c003c0304c33
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c124t⟩
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  decide +kernel
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 8580640777
noncomputable def c125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f033833333cc0c100c003c30f00c2
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c125t⟩
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  decide +kernel
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 8587040777
noncomputable def c126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcec33800e030b0c2c0380c1c304c3c00c003cf0f0002
noncomputable def c126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfc0f3ccff3333cfc330ccf033f33803330cf333
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c126t⟩
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tl.values = true := by
  decide +kernel
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tr.values = true := by
  decide +kernel
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 8590240777
noncomputable def c127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c33333cc00f03040c200c003c30f00ce
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c127t⟩
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  decide +kernel
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 8596640777
noncomputable def c128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03ff0f033833333cc33c030403c00c033030f00c2
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c128t⟩
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  decide +kernel
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 8599840777
noncomputable def c129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3010304f3c03f03fc00f0c3c00c00f00fc033c
noncomputable def c129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccf0ccccf303083c20338ff3
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c129t⟩
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tl.values = true := by
  decide +kernel
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tr.values = true := by
  decide +kernel
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 8603040777
noncomputable def c130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc38f0e30380c2003bc0e000833c0304c3c00c003cf0f0302
noncomputable def c130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ffc3ccf33ccff33f3ccc33f0cfcce0338cce00cc333
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c130t⟩
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tl.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tr.values = true := by
  decide +kernel
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 8606240777
noncomputable def c131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f033833333cc0c100c003c30f00c2
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c131t⟩
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  decide +kernel
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 8612640777
noncomputable def c132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f03f833333cc0c100c003c30f00c2
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c132t⟩
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  decide +kernel
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 8619040777
noncomputable def c133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f03f833333cfc020308c3c00c003c0304c3e
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c133t⟩
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  decide +kernel
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 8622240777
noncomputable def c134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c33333ccc0f03040c200c003c30f00fe
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c134t⟩
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  decide +kernel
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 8628640777
noncomputable def c135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040fc0ff00c130f033c00c03f000f0f3c
noncomputable def c135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33ccf30f080fe0cccff3
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c135t⟩
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tl.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tr.values = true := by
  decide +kernel
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 8631840777
noncomputable def c136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c103f03fc030433c00c003c30f0f3c
noncomputable def c136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33ccf30f080fe0cccff3
noncomputable def c136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c136tl c136tr
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c136t⟩
theorem c136tl_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tl.values = true := by
  decide +kernel
theorem c136tr_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tr.values = true := by
  decide +kernel
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c136tl c136tr (by decide +kernel) c136tl_closed c136tr_closed
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 8635040777
noncomputable def c137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33cff30ccccf3f03c3c203040c20cf003000f0c3c3cf00fe
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c137t⟩
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  decide +kernel
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 8638240777
noncomputable def c138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0f333c3f30ccccf3f03c0c10308c3c00c003c0cf00fe
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c138t⟩
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  decide +kernel
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 9857488777
noncomputable def c139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c33333ccc0d00c003c03040c2
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c139t⟩
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  decide +kernel
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 9857568777
noncomputable def c140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33cff30ccccf3f03c0c230f4f3d03f003000f033c03043c2
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c140t⟩
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  decide +kernel
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 11156640777
noncomputable def c141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c33333cc0c200c003c0304c0e
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c141t⟩
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  decide +kernel
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 11188640777
noncomputable def c142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33cff30ccccf3f03cc3e03083c203f003000f033c0304f3e
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c142t⟩
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  decide +kernel
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 14977456777
noncomputable def c143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdc30700d333400100c3c3000f00c1
noncomputable def c143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf3f3ccf33c308333cccff33
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c143t⟩
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tl.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tr.values = true := by
  decide +kernel
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 14977472777
noncomputable def c144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccd00f00c100c0c30f0c30c1
noncomputable def c144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffcf300ff03f3ccff33c308333cccccf3
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c144t⟩
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tl.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tr.values = true := by
  decide +kernel
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 14977496777
noncomputable def c145tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x400c1000f3f3f0fffc00c3cfc3c3f330ffcc00c30000c3f030ff0c3fcf0
noncomputable def c145tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccfcff3f3c0fc30f30f3ccfc3f00308f3cd3ff34f0cd0cc343f0d3f3340333
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c145t⟩
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tl.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tr.values = true := by
  decide +kernel
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 2) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 14977536777
noncomputable def c146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d33f4cc1f0040c1f307cf000f3c3000c303033c303c
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f33cfc3f0cfccc2f30bffd0ff4ffd0308333
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c146t⟩
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tl.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 14977552777
noncomputable def c147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc0c20ccccf30304cfd00c3c3000f3cfd
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c147t⟩
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  decide +kernel
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 16257440777
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3040c1330703c00c303000f3c01
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccf3330bcc20ccfc3f
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 17537440777
noncomputable def c149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0ccccf330ffc0200c003c03040c2
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c149t⟩
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  decide +kernel
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 21380640777
noncomputable def c150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3fccf30f383333fcc0c23ff00c133f003000f00fc0ff03c2
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c150t⟩
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  decide +kernel
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 21387040777
noncomputable def c151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ce0f3800e030b0c203380c1c304cfc00c003cf3f0002
noncomputable def c151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f0fff33ccccf3333ccc33f0cc0333f3bfcec0cc333
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c151t⟩
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tl.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tr.values = true := by
  decide +kernel
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 21390240777
noncomputable def c152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x308ffc03043c103f0cfc00c03f000f03fc
noncomputable def c152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff03ffcff0ffcff30f3833333cfc3f
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c152t⟩
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tl.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tr.values = true := by
  decide +kernel
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 21396640777
noncomputable def c153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3fcff30ccccf3f0fc0c23ff00c10cf00300cc003c33f03ce
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c153t⟩
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  decide +kernel
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 21399840777
noncomputable def c154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3043fc3ff030100f00fc00c00f00fc0cfc
noncomputable def c154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3fcfc3ff3fc33303083c20f38cf3
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c154t⟩
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tl.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tr.values = true := by
  decide +kernel
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 21403040777
noncomputable def c155tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304ffcfff0cfc00c003c0cf3cfc
noncomputable def c155tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3830e3c38c0e0c080c2003bc0e
noncomputable def c155tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c155tll c155tlr
noncomputable def c155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3ffff3f3ccff3f0fff330cccf3330ccfceff38033f0cccf3
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c155t⟩
theorem c155tll_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tll.values = true := by
  decide +kernel
theorem c155tlr_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tlr.values = true := by
  decide +kernel
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c155tll c155tlr (by decide +kernel) c155tll_closed c155tlr_closed
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tr.values = true := by
  decide +kernel
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 21406240777
noncomputable def c156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcff30ccccf3f0fc0c10308cfc00c003c3ff03ce
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c156t⟩
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  decide +kernel
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 21412640777
noncomputable def c157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0ff833333cc0c100c003c33f00c2
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c157t⟩
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  decide +kernel
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 21419040777
noncomputable def c158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0bc3e0307c02030bcfc3ff00fc00c003c33f3ffc
noncomputable def c158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcff330ffc3ffff8333f3f83fe3ff8cf3
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c158t⟩
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tl.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tr.values = true := by
  decide +kernel
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 21422240777
noncomputable def c159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf080c103083fc00c003c33f0ffc
noncomputable def c159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0ccccf33fcccff
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c159t⟩
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tl.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tr.values = true := by
  decide +kernel
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 21428640777
noncomputable def c160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c10ff0ffc03040fc00c03f000f0cfc
noncomputable def c160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccf30f083fe0cccff3
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c160t⟩
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tl.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tr.values = true := by
  decide +kernel
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 21431840777
noncomputable def c161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04ffc0304cfc00c003c03f03fc
noncomputable def c161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccf30f083fe0cccff3
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c161t⟩
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tl.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tr.values = true := by
  decide +kernel
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 21435040777
noncomputable def c162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3fcc33333cfc3f0f080c10308cfc00c003c3ff03fe
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c162t⟩
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  decide +kernel
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 21438240777
noncomputable def c163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe03040c20f083fc00c003c33f0ffc
noncomputable def c163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f33cc3f33fcccff
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c163t⟩
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tl.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tr.values = true := by
  decide +kernel
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 22657488777
noncomputable def c164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc33333cfc3f0304ccd00c003c0cf00c2
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c164t⟩
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  decide +kernel
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 22657568777
noncomputable def c165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3fcc33333cfc3f0308cfd3ff43fc00c003c03043c2
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c165t⟩
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  decide +kernel
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 23956640777
noncomputable def c166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc33333cfc3f03040c200c003c0cf0cce
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c166t⟩
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  decide +kernel
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 23988640777
noncomputable def c167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3fcc33333cfc3f33f80c20f083fc00c003c0304ffe
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c167t⟩
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  decide +kernel
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 779432777
noncomputable def c168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd00cbcc1c304cc10334c3cf0f003c00c0c30c0f00c1
noncomputable def c168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf33fccc333333bccecccf00e033bcf2c3c8cf2003b0ce
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c168t⟩
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tl.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tr.values = true := by
  decide +kernel
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 843432777
noncomputable def c169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f203370cd00cbc3c030403c00c0c3030f30c1
noncomputable def c169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fccfcce0ccf333033b0cef3c800ec038cce
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c169t⟩
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tl.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tr.values = true := by
  decide +kernel
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 843512777
noncomputable def c170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c80fdc3f403230f00c100c0c3000f30c1
noncomputable def c170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c338cce003b00e033bcce
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c170t⟩
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tl.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tr.values = true := by
  decide +kernel
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 3854608777
noncomputable def c171tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x304033c0ccf0003c000c0303000cc0303c
noncomputable def c171tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c0cce0003c0cf2003340032003c800ce
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c171t⟩
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tl.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tr.values = true := by
  decide +kernel
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 2) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 3854688777
noncomputable def c172tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30403fc0cff0003c000c0303000fc0303c
noncomputable def c172tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c0fce0003c0ff2003f40032003c800ce
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c172t⟩
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tl.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tr.values = true := by
  decide +kernel
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 2) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 16654608777
noncomputable def c173tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf20c0cb30320c334f33c0030730cd30cf0f03c00cf0003c000c0f0300c0f0333c
noncomputable def c173tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfcc33f000fc3ccecf338c03fcc33800ce0c3383cf2cc3c80cf2cf3c80cce
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c173t⟩
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tl.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tr.values = true := by
  decide +kernel
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 2) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 16654616777
noncomputable def c174tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf0f03c00cf0c33c30cc0003c000c0f03000cc0303c
noncomputable def c174tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30d0f3073cc100c3400c1030043c01cf0040cc1
noncomputable def c174tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62268) c174tll c174tlr
noncomputable def c174trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf2cc3c80cf20f3c800f2cc3343032cc0c830f2
noncomputable def c174trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33f000fcc03f00cfc3cce0c33b30ce0333b3cce
noncomputable def c174tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c174trl c174trr
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c174t⟩
theorem c174tll_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tll.values = true := by
  decide +kernel
theorem c174tlr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tlr.values = true := by
  decide +kernel
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62268) c174tll c174tlr (by decide +kernel) c174tll_closed c174tlr_closed
theorem c174trl_closed : every (GhostNGram.checkLocal c174M c174S 2) c174trl.values = true := by
  decide +kernel
theorem c174trr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174trr.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c174trl c174trr (by decide +kernel) c174trl_closed c174trr_closed
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 2) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 16654632777
noncomputable def c175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3203070c13334c3c00c3c3000f3c3c
noncomputable def c175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f00ff03f0cff0cec3c8cf20338cce
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c175t⟩
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tl.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tr.values = true := by
  decide +kernel
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 16654688777
noncomputable def c176tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3032cc0c830fd3cff000c1cc3f403fc30ff0003c000c0f0300c0f033fc
noncomputable def c176tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff30ffc003f0ff3b3fce300fc30cecc33b3ff203fc83ff2003380fce
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c176t⟩
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tl.values = true := by
  decide +kernel
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tr.values = true := by
  decide +kernel
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 2) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 16654696777
noncomputable def c177tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30ff730fd00ff73fc103f043fc10c3f4f3fc30ff033fc0c0f000303c0c0003c00ff000c1
noncomputable def c177tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3ff300fc03ffcff380fce0ff38003f0c33b3ff2003380ff2cc0c800f20ffcb30ce
noncomputable def c177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c177tl c177tr
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c177t⟩
theorem c177tl_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tl.values = true := by
  decide +kernel
theorem c177tr_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tr.values = true := by
  decide +kernel
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 2) c177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c177tl c177tr (by decide +kernel) c177tl_closed c177tr_closed
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 16654712777
noncomputable def c178tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cb0c133f4c3c00c3c3000f00c1
noncomputable def c178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03f0ffcccec3c80cec33803f
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c178t⟩
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tl.values = true := by
  decide +kernel
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tr.values = true := by
  decide +kernel
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 795432777
noncomputable def c179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcff30fcf3f0f3c0cf333cfcf0c3c00f303c33c003030c0f303fc3c3c
noncomputable def c179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3333338fce0c38cf23fc80ce0cc83cd00c8fc10304cc103340f2
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c179t⟩
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tl.values = true := by
  decide +kernel
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tr.values = true := by
  decide +kernel
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 859432777
noncomputable def c180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcfff0f3cf0f033cfcf0ff000f0f3000c0c3033c0c3c
noncomputable def c180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f383330c380ce33380f233c803203343cd0cc8ff2
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c180t⟩
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tl.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tr.values = true := by
  decide +kernel
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 222560777
noncomputable def c181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30303c80ce30f003000f00c1
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c181t⟩
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  decide +kernel
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 2846560777
noncomputable def c182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0ce0c0c0c300040c100c003c30f00f2
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c182t⟩
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  decide +kernel
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 15646560777
noncomputable def c183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307c3c300703c00c303000f0c3c
noncomputable def c183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0c300fccce03c8cf20338303
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c183t⟩
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tl.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tr.values = true := by
  decide +kernel
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 4638560777
noncomputable def c184t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330c3c0ce03c8cf2333bc3c030703c00c003c30f0cc1
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c184t⟩
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  decide +kernel
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 8478560777
noncomputable def c185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf033cccf0c3c00c003cc0f3c3c
noncomputable def c185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ccce0ccccf20304cc103c80ce
noncomputable def c185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c185tl c185tr
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c185t⟩
theorem c185tl_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tl.values = true := by
  decide +kernel
theorem c185tr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tr.values = true := by
  decide +kernel
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c185tl c185tr (by decide +kernel) c185tl_closed c185tr_closed
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 9758560777
noncomputable def c186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cf0f033cccf303c00c033000f0c3c
noncomputable def c186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f0338cce0ccc0f200040c13304cf2
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c186t⟩
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tl.values = true := by
  decide +kernel
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tr.values = true := by
  decide +kernel
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 17438560777
noncomputable def c187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330cfc0ce03c8cf2333bc3c030703c00c003c30f0cc1
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c187t⟩
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  decide +kernel
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 21278560777
noncomputable def c188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcff3cfc0ff30fcfcf00fc33f333cf0f033cc0f003003c003c30f0f3c
noncomputable def c188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3f383333338ff203383ce33c8fc103c8cc1fff00c10f043f2
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c188t⟩
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tl.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tr.values = true := by
  decide +kernel
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 22558560777
noncomputable def c189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf033cccf0c3c00c003cc0f3c3c
noncomputable def c189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccce0ccccf20304cc103c80ce
noncomputable def c189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c189tl c189tr
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c189t⟩
theorem c189tl_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tl.values = true := by
  decide +kernel
theorem c189tr_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tr.values = true := by
  decide +kernel
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c189tl c189tr (by decide +kernel) c189tl_closed c189tr_closed
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 2142560777
noncomputable def c190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff3ffc33f3cfc0ff0c3cf0f03f000c00f000f00fc
noncomputable def c190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330c3ccce0f38fce0fc8ff20f040f233c80ce
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c190t⟩
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tl.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tr.values = true := by
  decide +kernel
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 3422560777
noncomputable def c191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330c3ccf20338ccef0f00c100c003c30f00f2
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c191t⟩
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  decide +kernel
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 4702560777
noncomputable def c192t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330c3ccf20338ccef0f00c100c003c30f00f2
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c192t⟩
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  decide +kernel
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 8542560777
noncomputable def c193t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc30f03380f233c8ccefcf033c3cf0c3c00c003cf0f00c1
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c193t⟩
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  decide +kernel
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 9822560777
noncomputable def c194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ccce0ccccf203040f2033bf3c0cf0f3c30f00300cc003cf0f0001
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c194t⟩
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  decide +kernel
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 16222560777
noncomputable def c195t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330cfc0ce03c8cf2333bc3c030703c00c003c30f0cc1
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c195t⟩
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  decide +kernel
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 17502560777
noncomputable def c196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330cfccf20338ccef0f00c100c003c30f00f2
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c196t⟩
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  decide +kernel
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 21342560777
noncomputable def c197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc3ff0cfcfcf00fcf3f3c3c0cf003c00c00f030f0f3c
noncomputable def c197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc33f33383ce3f383f23fc80f203043c133c80ce
noncomputable def c197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c197tl c197tr
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c197t⟩
theorem c197tl_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tl.values = true := by
  decide +kernel
theorem c197tr_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tr.values = true := by
  decide +kernel
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c197tl c197tr (by decide +kernel) c197tl_closed c197tr_closed
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 22622560777
noncomputable def c198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc33f03380f233c8ccefcf033c3cf0c3c00c003cf0f00c1
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c198t⟩
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  decide +kernel
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 23902560777
noncomputable def c199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc33f03380f233c8ccefcf033c3cf0c3c00c003cf0f00c1
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c199t⟩
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  decide +kernel
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 25182560777
noncomputable def c200tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf23cf3f3c0307c3c00c003c30f033c
noncomputable def c200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0f300fccce3038f0e0338333
noncomputable def c200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c200tl c200tr
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c200t⟩
theorem c200tl_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tl.values = true := by
  decide +kernel
theorem c200tr_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tr.values = true := by
  decide +kernel
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c200tl c200tr (by decide +kernel) c200tl_closed c200tr_closed
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 3486560777
noncomputable def c201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cb0c103cb00100c003c30f00c1
noncomputable def c201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3f3ccf33c338333cccff33
noncomputable def c201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c201tl c201tr
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c201t⟩
theorem c201tl_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tl.values = true := by
  decide +kernel
theorem c201tr_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tr.values = true := by
  decide +kernel
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c201tl c201tr (by decide +kernel) c201tl_closed c201tr_closed
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 8606560777
noncomputable def c202t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f033833333cc0c100c003c30f00f2
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c202t⟩
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  decide +kernel
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 16286560777
noncomputable def c203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc103cbc010304cc1c0f0c3c00c303000f3c3c
noncomputable def c203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ff338333f3c80ce3338cf3
noncomputable def c203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c203tl c203tr
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c203t⟩
theorem c203tl_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tl.values = true := by
  decide +kernel
theorem c203tr_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tr.values = true := by
  decide +kernel
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c203tl c203tr (by decide +kernel) c203tl_closed c203tr_closed
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 21406560777
noncomputable def c204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff33cc3ce0cccff303c8ffc0304c3c00c003c33f00ce
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c204t⟩
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  decide +kernel
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 16680232777
noncomputable def c205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc32f034ccdf337c3c030403c00c3c3030f0c0d
noncomputable def c205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33f33fbcfe33cbcf203f803f
noncomputable def c205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c205tl c205tr
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c205t⟩
theorem c205tl_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tl.values = true := by
  decide +kernel
theorem c205tr_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tr.values = true := by
  decide +kernel
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c205tl c205tr (by decide +kernel) c205tl_closed c205tr_closed
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 1323432777
noncomputable def c206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf337fc133343c1f3f00c13f070fc30f00fcc3c0030f0c00f000f0cfc
noncomputable def c206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0f3ffbcfe0ffbffe03f8c3ef0f8ff203c83f2ffc8cfe
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c206t⟩
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tl.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tr.values = true := by
  decide +kernel
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 2603432777
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32c304ccdf334c3c00c3c3000f00c1
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3f0fec3c8c3e03f830f
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 3883432777
noncomputable def c208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32c304ccdf334c3c00c3c3000f00c1
noncomputable def c208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3f0fec3c8c3e03f830f
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c208t⟩
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tl.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tr.values = true := by
  decide +kernel
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 7723432777
noncomputable def c209tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f003c30f3cf000c3c30fcc3ff0
noncomputable def c209tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf337ffc3cf3f3cf3f00c1
noncomputable def c209tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c209tll c209tlr
noncomputable def c209trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf8c3ef0fbcf2f0cbf3203cbff2
noncomputable def c209trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cffe03f8cfef3fbffe
noncomputable def c209tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c209trl c209trr
noncomputable def c209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c209tl c209tr
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c209t⟩
theorem c209tll_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tll.values = true := by
  decide +kernel
theorem c209tlr_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tlr.values = true := by
  decide +kernel
theorem c209tl_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c209tll c209tlr (by decide +kernel) c209tll_closed c209tlr_closed
theorem c209trl_closed : every (GhostNGram.checkLocal c209M c209S 1) c209trl.values = true := by
  decide +kernel
theorem c209trr_closed : every (GhostNGram.checkLocal c209M c209S 1) c209trr.values = true := by
  decide +kernel
theorem c209tr_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c209trl c209trr (by decide +kernel) c209trl_closed c209trr_closed
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c209tl c209tr (by decide +kernel) c209tl_closed c209tr_closed
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 15403432777
noncomputable def c210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf3340c13307cc1c0f0c3c00c3c3000f3c3c
noncomputable def c210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfccfef3f833f30fbc3e03c8cf2f3c80fe
noncomputable def c210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c210tl c210tr
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c210t⟩
theorem c210tl_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tl.values = true := by
  decide +kernel
theorem c210tr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tr.values = true := by
  decide +kernel
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c210tl c210tr (by decide +kernel) c210tl_closed c210tr_closed
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 16683432777
noncomputable def c211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8ccdf337c3230f3c3c00c3c3000f00c1
noncomputable def c211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff3f833f3cfc0fef3c8c3ef0f8cfe
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c211t⟩
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tl.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tr.values = true := by
  decide +kernel
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 20523432777
noncomputable def c212tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf003c30f3c3c03c3cf000c3c30fcc3ff0
noncomputable def c212tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337ffc03043c1f3f03fcfcf00fc33f0ffc
noncomputable def c212tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c212tll c212tlr
noncomputable def c212trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f83f2ffc8c3efcc80f23f37fcdf0cbcf2
noncomputable def c212trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffffe0cfcf3ff3f83fefcf80fe33f8ffe
noncomputable def c212tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c212trl c212trr
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c212t⟩
theorem c212tll_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tll.values = true := by
  decide +kernel
theorem c212tlr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tlr.values = true := by
  decide +kernel
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c212tll c212tlr (by decide +kernel) c212tll_closed c212tlr_closed
theorem c212trl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212trl.values = true := by
  decide +kernel
theorem c212trr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212trr.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c212trl c212trr (by decide +kernel) c212trl_closed c212trr_closed
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 23083432777
noncomputable def c213tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f003c30f3cf000c3c30fcc3ff0
noncomputable def c213tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf337ffc3cf3f3cf3f00c1
noncomputable def c213tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c213tll c213tlr
noncomputable def c213trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf8c3ef0fbcf2f0cbf3203cbff2
noncomputable def c213trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcffe03f8cfef3fbffe
noncomputable def c213tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c213trl c213trr
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c213t⟩
theorem c213tll_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tll.values = true := by
  decide +kernel
theorem c213tlr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tlr.values = true := by
  decide +kernel
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c213tll c213tlr (by decide +kernel) c213tll_closed c213tlr_closed
theorem c213trl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213trl.values = true := by
  decide +kernel
theorem c213trr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213trr.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c213trl c213trr (by decide +kernel) c213trl_closed c213trr_closed
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 1323512777
noncomputable def c214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3203c8cfdf3f00c1f3f40fcc3f003c00c3c3030f0cfc
noncomputable def c214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fffe0ff8ffe0f3c0fe33f8c3e3fcbff2f0fbcfe
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c214t⟩
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tl.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tr.values = true := by
  decide +kernel
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 3883512777
noncomputable def c215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32c304cfdf3f4c3c00c3c3000f00c1
noncomputable def c215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0fec3c8c3e03f83cf
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c215t⟩
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tl.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tr.values = true := by
  decide +kernel
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part096

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part096
noncomputable def c216M : Machine 4 := unpackMachine4 7723512777
noncomputable def c216tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cffc003c30f3f3000c3c300cc3cf0
noncomputable def c216tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfdf3f7ffc3cf3f3cf3f00c1
noncomputable def c216tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c216tll c216tlr
noncomputable def c216trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf8c3ef0fbcf2f0cbf3203cbff2
noncomputable def c216trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cffe03f8cfef3fbffe
noncomputable def c216tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c216trl c216trr
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c216t⟩
theorem c216tll_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tll.values = true := by
  decide +kernel
theorem c216tlr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tlr.values = true := by
  decide +kernel
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c216tll c216tlr (by decide +kernel) c216tll_closed c216tlr_closed
theorem c216trl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216trl.values = true := by
  decide +kernel
theorem c216trr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216trr.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c216trl c216trr (by decide +kernel) c216trl_closed c216trr_closed
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 10283512777
noncomputable def c217tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f20cfc8f3f2fc0cbf0fd3c0c800f200304f0fcfc3f0003c000c3f0300c0f0f0fd
noncomputable def c217tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3ff3cffcff833fe3cff833cf3c3fbff3e003f83f3efc0f80f3e3fcfbf0fe
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c217t⟩
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 2) c217tl.values = true := by
  decide +kernel
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 2) c217tr.values = true := by
  decide +kernel
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 2) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 14123512777
noncomputable def c218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3203c80c133f7cfd30f0cfc00c3c3000f3cfc
noncomputable def c218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcffff3f83fef0f80fe33f8ffe
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c218t⟩
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tl.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tr.values = true := by
  decide +kernel
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 15403512777
noncomputable def c219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff03f80f230f83fff3f40c133f403c00c3c3030f3c32
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c219t⟩
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  decide +kernel
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 16683512777
noncomputable def c220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8cfdf3f4c3c00c3c3000f00c1
noncomputable def c220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfe30fbc3e03fbcfe
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c220t⟩
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tl.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tr.values = true := by
  decide +kernel
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 20523512777
noncomputable def c221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfd0304ffcfff03c133f0c3c03f03f000c3c3000f03fc
noncomputable def c221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffffe0ff8ffe0ffc0fe33f8c3e03c83f2f0fbcfe
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c221t⟩
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tl.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tr.values = true := by
  decide +kernel
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 23083512777
noncomputable def c222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3203c80c133f7cfd30f0cfc00c3c3000f0ffc
noncomputable def c222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83ff33fbcfe30fbc3e03f83fe
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c222t⟩
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tl.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tr.values = true := by
  decide +kernel
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 3886608777
noncomputable def c223tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3304c0cdcccf0033c0ccf000c10c0f33330000f00330000c330300ccc3303c
noncomputable def c223tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3f330f0c03c0cfe333fb300f003f80cf2333c800f233334c032303c8c0fe
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c223t⟩
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tl.values = true := by
  decide +kernel
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tr.values = true := by
  decide +kernel
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 2) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 3886688777
noncomputable def c224tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbba601d76a26a9d779da800239de5a9000880006a400235de5a926a98075da800095de5230000677918000080001232ee38000180000000006026a3800018000015de4600002677948c
noncomputable def c224tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1d350ebbccd05dc3aef3341770003a9d54d4000ea75d350003a9d54d43aef33400be779db80000000c80400b8075db89aa79de76a2ee9e779da8002f5de76e00006f23201
noncomputable def c224tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3223867334056) c224tll c224tlr
noncomputable def c224trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x54d43aee799d350ebb9e654d4000e758000000dbc60001bcb6f19d3500039d600000026249535000038205dc0000e080000ebbcdd74d5bcef3341776f3bccd0001bcef3740006f29892
noncomputable def c224trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x26a9e77956fbba79de55be6a9d77956f9aa601d55beee9807556fbba75de55bc00b8000737002f5de5cdc1776f3b9e654d5bcee799d356f3b9e69aa6000143c00be779737
noncomputable def c224tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 100678744550) c224trl c224trr
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1457452727501) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1bcec75de779aef201d40018000), (unpackWindows 7 3 5 0x5eee9cd5305dce9a95350000), c224t⟩
theorem c224tll_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tll.values = true := by
  decide +kernel
theorem c224tlr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tlr.values = true := by
  decide +kernel
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3223867334056) c224tll c224tlr (by decide +kernel) c224tll_closed c224tlr_closed
theorem c224trl_closed : every (GhostNGram.checkLocal c224M c224S 2) c224trl.values = true := by
  decide +kernel
theorem c224trr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224trr.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 100678744550) c224trl c224trr (by decide +kernel) c224trl_closed c224trr_closed
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 2) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1457452727501) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 14126712777
noncomputable def c225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c80fe0304cfdf3f7c3c33f003c00c3c3030f3cfc
noncomputable def c225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fffff8c3ff3f83fe3ffbc3f
noncomputable def c225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c225tl c225tr
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c225t⟩
theorem c225tl_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tl.values = true := by
  decide +kernel
theorem c225tr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tr.values = true := by
  decide +kernel
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c225tl c225tr (by decide +kernel) c225tl_closed c225tr_closed
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 16686608777
noncomputable def c226tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0c800f2fc33400c13c334f0323ccf3f03c0ccf0003c000c3f0300c0f3f33c
noncomputable def c226tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf33ffccfff03fff3f8303f0ccfc0cfe0f3f8f0fefc3c800fefc3f8fcfe
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c226t⟩
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 2) c226tl.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 2) c226tr.values = true := by
  decide +kernel
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 2) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 16686616777
noncomputable def c227tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x1030f03c3c000f3f3f0fffc0303cfc3c3f330ffcc00c30000c3f030ff0c3fcf0
noncomputable def c227tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3f003f8303f3fcc8fc323ccc800f23ff34fccd3cf343f0d03034330d3c334f032
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c227t⟩
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tl.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tr.values = true := by
  decide +kernel
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 2) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 16686632777
noncomputable def c228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8ccdf337c3230f3c3c00c3c3000f00c1
noncomputable def c228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffcfef3c80fe33f8c3f
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c228t⟩
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tl.values = true := by
  decide +kernel
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tr.values = true := by
  decide +kernel
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 16686688777
noncomputable def c229tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0cbf03200304f0fdfc3f433fc3cff0003c000c3f0300c0f3f3fc
noncomputable def c229tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffff3ff0c0fff03f0cffc3ffe3fffbf0fe003f8f0fe03ffbfffe
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c229t⟩
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tl.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tr.values = true := by
  decide +kernel
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 2) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 16686712777
noncomputable def c230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8cfdf3f4c3c00c3c3000f00c1
noncomputable def c230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcc3f03f8cfef3fbc3f
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c230t⟩
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tl.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tr.values = true := by
  decide +kernel
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 24558560777
noncomputable def c231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03f83c330fc0c100c003c30f00f2
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c231t⟩
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  decide +kernel
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 25198560777
noncomputable def c232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff80fe33f80c100c003c30f00f2
noncomputable def c232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c232t⟩
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tl.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tr.values = true := by
  decide +kernel
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 14398560777
noncomputable def c233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0fe0f0c0c100c003c30f00f2
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c233t⟩
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  decide +kernel
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 16958560777
noncomputable def c234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f80fe0f0c0c100c003c30f00f2
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c234t⟩
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  decide +kernel
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 830576777
noncomputable def c235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33370c1c03400100c003c30f00c1
noncomputable def c235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf0fe03cb0f203f83f3
noncomputable def c235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c235tl c235tr
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c235t⟩
theorem c235tl_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tl.values = true := by
  decide +kernel
theorem c235tr_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tr.values = true := by
  decide +kernel
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c235tl c235tr (by decide +kernel) c235tl_closed c235tr_closed
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 830584777
noncomputable def c236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccdc0cb0cdf0340cd33340c1c30403c00c0c3030f0c0d
noncomputable def c236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f333cfcf3cfcf0fe03cf03ec3c803e03fb0f3
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c236t⟩
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tl.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tr.values = true := by
  decide +kernel
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 12414560777
noncomputable def c237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c3330fcccfe3fc80fe3ff80f2fff00c1f0f003000f0c3cf3f0cf2
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c237t⟩
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  decide +kernel
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 15038560777
noncomputable def c238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f3f0ffcfff3c3c00c003c30f0cfc
noncomputable def c238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcffe03f8cfe0ff83f3
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c238t⟩
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tl.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tr.values = true := by
  decide +kernel
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 17598560777
noncomputable def c239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff0f80fe0fcc0c100c003c30f00f2
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c239t⟩
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  decide +kernel
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 11905952777
noncomputable def c240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f2000f0030304c0d00c0c3000f00cd
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c240t⟩
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  decide +kernel
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 18305952777
noncomputable def c241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0f2c00cc030304c0d00c0c3000f00cd
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c241t⟩
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  decide +kernel
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 24705952777
noncomputable def c242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303433c0304f3000c0c300cc003c
noncomputable def c242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff0c300ff30303340f2c00c0c3
noncomputable def c242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c242tl c242tr
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c242t⟩
theorem c242tl_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tl.values = true := by
  decide +kernel
theorem c242tr_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tr.values = true := by
  decide +kernel
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c242tl c242tr (by decide +kernel) c242tl_closed c242tr_closed
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 8257952777
noncomputable def c243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f003300cc0d00c003c03040f2
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c243t⟩
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  decide +kernel
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 21057952777
noncomputable def c244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3034ccd0ff00c10f04ff000f0cf000c00f00fc00fc
noncomputable def c244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ffc00cc033f340f20fc803f
noncomputable def c244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c244tl c244tr
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c244t⟩
theorem c244tl_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tl.values = true := by
  decide +kernel
theorem c244tr_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tr.values = true := by
  decide +kernel
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c244tl c244tr (by decide +kernel) c244tl_closed c244tr_closed
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 23617952777
noncomputable def c245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff003300cc0d00c003c03040f2
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c245t⟩
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  decide +kernel
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 21185952777
noncomputable def c246tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03f0cfc0ff0c3c0cf000c0c3003c3cf0
noncomputable def c246tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff043c1cf04fc1cff00c103f30fc0ff30c1
noncomputable def c246tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c246tll c246tlr
noncomputable def c246trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c8fcdff340f2f3343cd03370cd33373cd
noncomputable def c246trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffc0cc03fcfc8ff2ffcb03f
noncomputable def c246tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c246trl c246trr
noncomputable def c246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c246tl c246tr
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c246t⟩
theorem c246tll_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tll.values = true := by
  decide +kernel
theorem c246tlr_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tlr.values = true := by
  decide +kernel
theorem c246tl_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c246tll c246tlr (by decide +kernel) c246tll_closed c246tlr_closed
theorem c246trl_closed : every (GhostNGram.checkLocal c246M c246S 1) c246trl.values = true := by
  decide +kernel
theorem c246trr_closed : every (GhostNGram.checkLocal c246M c246S 1) c246trr.values = true := by
  decide +kernel
theorem c246tr_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c246trl c246trr (by decide +kernel) c246trl_closed c246trr_closed
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c246tl c246tr (by decide +kernel) c246tl_closed c246tr_closed
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 12545952777
noncomputable def c247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcd33343cd30340c10f04f0d03f003c0cf0cf000c00f03fc03fc
noncomputable def c247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf033f00fcc3f0cfc3cf3333cccc330fcb0330ccf3f3
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c247t⟩
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tl.values = true := by
  decide +kernel
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tr.values = true := by
  decide +kernel
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 25345952777
noncomputable def c248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd0f340c10f04c0d00f00fc00c0cf00fc03fc
noncomputable def c248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ff33cc3f303c83f2c0ccff3
noncomputable def c248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c248tl c248tr
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c248t⟩
theorem c248tl_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tl.values = true := by
  decide +kernel
theorem c248tr_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tr.values = true := by
  decide +kernel
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c248tl c248tr (by decide +kernel) c248tl_closed c248tr_closed
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 8897952777
noncomputable def c249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfcfccff3c3cf033cccccf33c340c1303403c00c03300cf00f2
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c249t⟩
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  decide +kernel
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 21697952777
noncomputable def c250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0d33343fc03043c13fc003c00c0cf00fc00fc
noncomputable def c250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffc0cccf33f340f20fcb03f
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c250t⟩
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tl.values = true := by
  decide +kernel
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tr.values = true := by
  decide +kernel
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 718784777
noncomputable def c251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd0ccbc0df304c0d03340c1c30403c00c0c30c0f0cc1
noncomputable def c251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf033c038c0ef038cf2f3c80f23ccbf32c3c800e
noncomputable def c251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c251tl c251tr
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c251t⟩
theorem c251tl_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tl.values = true := by
  decide +kernel
theorem c251tr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tr.values = true := by
  decide +kernel
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c251tl c251tr (by decide +kernel) c251tl_closed c251tr_closed
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 10261192777
noncomputable def c252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f003800f03cbc0d00c8cf23304c01030403c00c3030c0f0c0d
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c252t⟩
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  decide +kernel
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 10264392777
noncomputable def c253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303c00e003c0f2f03403233c8cc130040c1c0f0030c0c003c0004c0d
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c253t⟩
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  decide +kernel
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 10293192777
noncomputable def c254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf040c13304c0103f30fc3c0433c00f303c03c0030c0c3330c3c333c
noncomputable def c254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3cc0f0c3c03e0fc8ff2003c0f2f334032fc34c0df034f0d3334cf2
noncomputable def c254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c254tl c254tr
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c254t⟩
theorem c254tl_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tl.values = true := by
  decide +kernel
theorem c254tr_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tr.values = true := by
  decide +kernel
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c254tl c254tr (by decide +kernel) c254tl_closed c254tr_closed
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 10296392777
noncomputable def c255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f00f800f03cbc0d00c8cf23304c01030403c00c3030c0f0c0d
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c255t⟩
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  decide +kernel
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 12033992777
noncomputable def c256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f000c00f03cbc0d00c8cf23304c01030403c00c3030c0f0c0d
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c256t⟩
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  decide +kernel
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 14337992777
noncomputable def c257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0f20c0c0c30304c0d00c0c3000f00cd
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c257t⟩
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  decide +kernel
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 14593992777
noncomputable def c258tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3f30c3c0cf0f0c333000c303030c0f30
noncomputable def c258tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c070fccff0c01c0f033c3fc3ff000f333c
noncomputable def c258tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13296) c258tll c258tlr
noncomputable def c258trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf340cd3337ccdf034f0d3304fc13037f0d
noncomputable def c258trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc03f30fc33f33c8ff2ff3403203c8303
noncomputable def c258tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c258trl c258trr
noncomputable def c258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c258tl c258tr
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c258t⟩
theorem c258tll_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tll.values = true := by
  decide +kernel
theorem c258tlr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tlr.values = true := by
  decide +kernel
theorem c258tl_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13296) c258tll c258tlr (by decide +kernel) c258tll_closed c258tlr_closed
theorem c258trl_closed : every (GhostNGram.checkLocal c258M c258S 1) c258trl.values = true := by
  decide +kernel
theorem c258trr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258trr.values = true := by
  decide +kernel
theorem c258tr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c258trl c258trr (by decide +kernel) c258trl_closed c258trr_closed
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c258tl c258tr (by decide +kernel) c258tl_closed c258tr_closed
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 24833992777
noncomputable def c259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0d3c34fc10304cc1303733cc3f303c00c003c0cf33fc
noncomputable def c259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfc0ff0f0c03f30fccf23fc8332f337fcd03c80c3
noncomputable def c259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c259tl c259tr
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c259t⟩
theorem c259tl_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tl.values = true := by
  decide +kernel
theorem c259tr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tr.values = true := by
  decide +kernel
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c259tl c259tr (by decide +kernel) c259tl_closed c259tr_closed
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 1310808777
noncomputable def c260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333830f03c8c3d33f43f20307c3c03f00f000c3c3000f03c1
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c260t⟩
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  decide +kernel
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 2590808777
noncomputable def c261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ccfd03c8ccef0f00c100c3c3000f0c3d
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c261t⟩
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  decide +kernel
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 3870808777
noncomputable def c262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ccfd03c8ccef0f00c100c3c3000f0c3d
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c262t⟩
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  decide +kernel
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 7710808777
noncomputable def c263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c0cf3f3cf3c3ff000c3c30fcc003c
noncomputable def c263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f03c8cce3f38cfd0304c3d3cf4ffd
noncomputable def c263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c263tl c263tr
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c263t⟩
theorem c263tl_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tl.values = true := by
  decide +kernel
theorem c263tr_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tr.values = true := by
  decide +kernel
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c263tl c263tr (by decide +kernel) c263tl_closed c263tr_closed
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 8990808777
noncomputable def c264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cf3f003cf0f033cfcc3cf000c3c300cc3ff0
noncomputable def c264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c0f23338fce3cf4cfd00040c130f4ffd
noncomputable def c264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c264tl c264tr
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c264t⟩
theorem c264tl_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tl.values = true := by
  decide +kernel
theorem c264tr_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tr.values = true := by
  decide +kernel
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c264tl c264tr (by decide +kernel) c264tl_closed c264tr_closed
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 15390808777
noncomputable def c265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4cc1f304c3dc0f3c3c00c3c3000f00c1
noncomputable def c265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff33833f3cffcf2f3f40f233c8cce
noncomputable def c265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c265tl c265tr
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c265t⟩
theorem c265tl_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tl.values = true := by
  decide +kernel
theorem c265tr_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tr.values = true := by
  decide +kernel
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c265tl c265tr (by decide +kernel) c265tl_closed c265tr_closed
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 16670808777
noncomputable def c266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4c3df0f7c3c00c3c3000f00c1
noncomputable def c266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccce03c8cf2f3cbcce
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c266t⟩
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tl.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tr.values = true := by
  decide +kernel
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 20510808777
noncomputable def c267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3cfcf0f033cfcf3cf0ffc3f3000c3c3003c003c
noncomputable def c267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3833f03c83f23338f3d33f43c1fff00c130f4ffd
noncomputable def c267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c267tl c267tr
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c267t⟩
theorem c267tl_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tl.values = true := by
  decide +kernel
theorem c267tr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tr.values = true := by
  decide +kernel
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c267tl c267tr (by decide +kernel) c267tl_closed c267tr_closed
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 21790808777
noncomputable def c268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c0cf3f3cf3c3ff000c3c30fcc003c
noncomputable def c268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f03c8cce3f38cfd0304c3d3cf4ffd
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c268t⟩
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tl.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tr.values = true := by
  decide +kernel
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 23070808777
noncomputable def c269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c0cf3f3cf3c3ff000c3c30fcc003c
noncomputable def c269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f03c8cce3f38cfd0304c3d3cf4ffd
noncomputable def c269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c269tl c269tr
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c269t⟩
theorem c269tl_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tl.values = true := by
  decide +kernel
theorem c269tr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tr.values = true := by
  decide +kernel
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c269tl c269tr (by decide +kernel) c269tl_closed c269tr_closed
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 1342808777
noncomputable def c270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f83cf33f40f20fc80fc030403c00c3c30f0f0c3d
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c270t⟩
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  decide +kernel
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 7742808777
noncomputable def c271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf003cf0f033cfcc3cf000c3c300cc3ff0
noncomputable def c271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c0f233f8ffe3cf4cfdfff00c130f4ffd
noncomputable def c271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c271tl c271tr
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c271t⟩
theorem c271tl_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tl.values = true := by
  decide +kernel
theorem c271tr_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tr.values = true := by
  decide +kernel
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c271tl c271tr (by decide +kernel) c271tl_closed c271tr_closed
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 9022808777
noncomputable def c272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff00fcf3f03fc0fc003c00c3c3003c3c3c
noncomputable def c272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3f233f8ffe33f4ffd03043c130f40f2
noncomputable def c272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c272tl c272tr
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c272t⟩
theorem c272tl_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tl.values = true := by
  decide +kernel
theorem c272tr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tr.values = true := by
  decide +kernel
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c272tl c272tr (by decide +kernel) c272tl_closed c272tr_closed
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 15422808777
noncomputable def c273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccfd03c8cfef0f00c100c3c3000f0c3d
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c273t⟩
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  decide +kernel
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 16702808777
noncomputable def c274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccfd03c8cfef0f00c100c3c3000f0c3d
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c274t⟩
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  decide +kernel
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 20542808777
noncomputable def c275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc03f3cfc0ff003c00c3c300fc3c3c
noncomputable def c275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0fc8cfe3ff8ffd0f04c3d33f40f2
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c275t⟩
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tl.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tr.values = true := by
  decide +kernel
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 21822808777
noncomputable def c276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f3f03fcfff3c3c00c3c3000f00fc
noncomputable def c276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfe3ff80f230f4cfd3ff43f2
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c276t⟩
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tl.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tr.values = true := by
  decide +kernel
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 23102808777
noncomputable def c277t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff33f8ffe03c8cfd3ff43f20307cfcfff003c00c3c30f0f0c3d
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c277t⟩
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  decide +kernel
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 405232777
noncomputable def c278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0fcc30338f3d03cbc03030433c3cf003c00c033030f0c3d
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c278t⟩
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  decide +kernel
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 414832777
noncomputable def c279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0fcc3f00c0f2033830330f4f3c0304c3c00c003c0cf0f3d
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c279t⟩
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  decide +kernel
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 446832777
noncomputable def c280t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff0fcc30f0fc0303c80fefc0cc3d3cf00c130f00300cc003c0cf0f3d
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c280t⟩
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  decide +kernel
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 533232777
noncomputable def c281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c8c0e030403000f0c3d
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c281t⟩
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  decide +kernel
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 8258032777
noncomputable def c282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f03cbc03030403000f0c3d
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c282t⟩
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  decide +kernel
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 1035632777
noncomputable def c283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f4cc103070c1f304cfcf3f003c00c3030c0f0c01
noncomputable def c283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff3bc330f3b3ce3f3800e0338cf203cb0f2f3cb0ce
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c283t⟩
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tl.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tr.values = true := by
  decide +kernel
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 1045232777
noncomputable def c284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf30f38f3d03cbc330304cfc3ff003c00c03300cf0c3d
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c284t⟩
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  decide +kernel
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 1061232777
noncomputable def c285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc0f20ff80c100c003c33f0c3d
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c285t⟩
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  decide +kernel
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 1067632777
noncomputable def c286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc130f7c010304cc1c0f0cfc00c303000f3cfc
noncomputable def c286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef0cfcfe0ff8ffef3cbc3ef0c80f233c8cfe
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c286t⟩
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tl.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tr.values = true := by
  decide +kernel
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 1173232777
noncomputable def c287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcfc333338fcefcccc3d3cf433c00c003c03040f2
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c287t⟩
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  decide +kernel
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 8898032777
noncomputable def c288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3fcf3f0cff33ffccc3d3cf433c00c003c03040f2
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c288t⟩
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  decide +kernel
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 222864777
noncomputable def c289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30303c80ce030403000f0c3d
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c289t⟩
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  decide +kernel
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 10261272777
noncomputable def c290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40c1330433c00c003cc0f333c
noncomputable def c290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c30e033c0f23cf7f3d0cc8cf2
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c290t⟩
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tl.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tr.values = true := by
  decide +kernel
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 10264472777
noncomputable def c291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1ccf0001030703c00c033000f033c
noncomputable def c291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf33c830e033c332f0f4f3dfcf40f2
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c291t⟩
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tl.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tr.values = true := by
  decide +kernel
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 10293272777
noncomputable def c292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f4fc130f4cc1cff00c10f070fcccf00fcc0f003003c003c0cf03fc
noncomputable def c292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf333c3cf0cf83f23fc80cf03cbffd0ccbcfdfcf4cfd3ff4cf2
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c292t⟩
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tl.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tr.values = true := by
  decide +kernel
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 10296472777
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40c1330433c00c003cc0f333c
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c33e033c0f23cf7f3d0cc8cf2
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 12034072777
noncomputable def c294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f040c13304c01c3f33fc3c0433c00f303cc3c0030c0c3330cfc333c
noncomputable def c294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf033cccf0c0cff2000c30f03cbffd00cbf3df0f4f3df3f4cf2
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c294t⟩
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tl.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tr.values = true := by
  decide +kernel
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 14126872777
noncomputable def c295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf203f8cfd0304c3df3f7c3c33f003c00c3c3030f3cfc
noncomputable def c295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fcffef3f83fefff80ff
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c295t⟩
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tl.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tr.values = true := by
  decide +kernel
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 16677272777
noncomputable def c296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff03c8c3e33f80c130f403c00c3c30f0f0cfd
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c296t⟩
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  decide +kernel
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 18626072777
noncomputable def c297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8cfdf3f40c100c3c3000f0c3d
noncomputable def c297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c297t⟩
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tl.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tr.values = true := by
  decide +kernel
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 24834072777
noncomputable def c298tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4cc13f04c3dc3f33fc00c003cc0f00c1
noncomputable def c298tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3ff33c8ff2fff433203c83c3
noncomputable def c298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c298tl c298tr
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c298t⟩
theorem c298tl_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tl.values = true := by
  decide +kernel
theorem c298tr_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tr.values = true := by
  decide +kernel
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 1) c298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c298tl c298tr (by decide +kernel) c298tl_closed c298tr_closed
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 398928777
noncomputable def c299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0f0c33c380f2303b003030403c0cf033000c0c303cc00cd
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c299t⟩
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  decide +kernel
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 398944777
noncomputable def c300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccd0cf00c10334f30fcc3c3000c0c300cc003c
noncomputable def c300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3c30ff0ec00f303f03830e03c8cf23038f0e
noncomputable def c300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c300tl c300tr
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c300t⟩
theorem c300tl_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tl.values = true := by
  decide +kernel
theorem c300tr_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tr.values = true := by
  decide +kernel
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c300tl c300tr (by decide +kernel) c300tl_closed c300tr_closed
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 398952777
noncomputable def c301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0f0c3c00cc0e3c38303033433c0304f3000c0c3000f00f2
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c301t⟩
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  decide +kernel
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 399032777
noncomputable def c302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf0f0c30f0f0033038f0ecc0c0fd0cf00c13cc003030c033000f00f2
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c302t⟩
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  decide +kernel
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 8270880777
noncomputable def c303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f003300c0f200c003c0304c0e
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c303t⟩
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  decide +kernel
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 9550880777
noncomputable def c304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf303b003300c0c100c003c00040f2
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c304t⟩
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  decide +kernel
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 22350880777
noncomputable def c305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff003300c0f200c003c0304c0e
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c305t⟩
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  decide +kernel
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 718944777
noncomputable def c306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333203370cd0cc80c100c0c3000f30c1
noncomputable def c306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc0ef038cf2fcc80f2c3cbcf2
noncomputable def c306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c306tl c306tr
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c306t⟩
theorem c306tl_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tl.values = true := by
  decide +kernel
theorem c306tr_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tr.values = true := by
  decide +kernel
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c306tl c306tr (by decide +kernel) c306tl_closed c306tr_closed
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 1038896777
noncomputable def c307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec0cc0cd0f340f200040c100c0cf000f000d
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c307t⟩
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  decide +kernel
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 1038928777
noncomputable def c308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cccf0f33c380f2303b033030403c0cf0cf000c03303fc03cd
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c308t⟩
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  decide +kernel
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 1038976777
noncomputable def c309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc1f0f7c010304cc1f3c003c00c303033c303c
noncomputable def c309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcf2303bc0efff40f2f3f43fd3ff4cf2
noncomputable def c309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c309tl c309tr
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c309t⟩
theorem c309tl_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tl.values = true := by
  decide +kernel
theorem c309tr_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tr.values = true := by
  decide +kernel
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c309tl c309tr (by decide +kernel) c309tl_closed c309tr_closed
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 8910880777
noncomputable def c310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfcfccff3c3cf033cccccf330380c103c803c00c03300cf0f0e
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c310t⟩
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  decide +kernel
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 1317352777
noncomputable def c311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f830f0fc8ccd03c8c3e0307c3c03f00f000c3c3000f03c1
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c311t⟩
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  decide +kernel
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 2597352777
noncomputable def c312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c0f230f80c100c3c3000f0ccd
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c312t⟩
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  decide +kernel
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 3877352777
noncomputable def c313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c0f230f80c100c3c3000f0ccd
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c313t⟩
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  decide +kernel
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 7717352777
noncomputable def c314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf830f03c8ccd3f34c3e0cf3ff000f3f3000c3c30f3c00c1
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c314t⟩
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  decide +kernel
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 8997352777
noncomputable def c315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cc3e3cf8fcd0304ccd03c833cffc003cfcc0030f0c0330f3c0001
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c315t⟩
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  decide +kernel
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 10277352777
noncomputable def c316tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3b3580718e001ea38e376007ac638dd8ecd6000e380002000048c00000000603b35800018003da000060007a8078dd8
noncomputable def c316tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3c71bc553f6718c70b40078003c35000e3c6f154fd98071c2decd718c638000000032013f66000f0b4fd98e31c2d
noncomputable def c316tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4068825307360) c316tll c316tlr
noncomputable def c316trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7ec71b9e2000f8de3b6807e80039e201fa3c6e78800780006a60001bc58e08fd9800058e00000025e480038078eda
noncomputable def c316trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7ec638b4f000001e2cfc07e8078b4f01fa38e2d3c003c716af63f6638e17b8fd9c6385ee000e3c5abd80006378b1f
noncomputable def c316tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1089177355758) c316trl c316trr
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15819650) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x11c6c78de3788c7038e003c46311c6201c40018000), (unpackWindows 5 3 5 0xfd3f66003c0038000), c316t⟩
theorem c316tll_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tll.values = true := by
  decide +kernel
theorem c316tlr_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tlr.values = true := by
  decide +kernel
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4068825307360) c316tll c316tlr (by decide +kernel) c316tll_closed c316tlr_closed
theorem c316trl_closed : every (GhostNGram.checkLocal c316M c316S 2) c316trl.values = true := by
  decide +kernel
theorem c316trr_closed : every (GhostNGram.checkLocal c316M c316S 2) c316trr.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1089177355758) c316trl c316trr (by decide +kernel) c316trl_closed c316trr_closed
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 2) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15819650) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 15397352777
noncomputable def c317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334cc1f30703c00c3c3000f00c1
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3e03c8cf2f3cbc3e
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c317t⟩
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tl.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 16677352777
noncomputable def c318t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0fbcf230f833f03c8ccdf33403c00c3c300304cf2
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c318t⟩
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  decide +kernel
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 20517352777
noncomputable def c319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3cfcf0f033cfcf3cf0ffc3f3000c3c3003c003c
noncomputable def c319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff833f30f8f3e33f8fcd03c83c1fff00c133343f2
noncomputable def c319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c319tl c319tr
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c319t⟩
theorem c319tl_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tl.values = true := by
  decide +kernel
theorem c319tr_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tr.values = true := by
  decide +kernel
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c319tl c319tr (by decide +kernel) c319tl_closed c319tr_closed
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 21797352777
noncomputable def c320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf833f03c8ccd3f34c3e0cf3ff000f3f3000c3c30f3c00c1
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c320t⟩
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  decide +kernel
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 23077352777
noncomputable def c321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf833f03c8ccd3f34c3e0cf3ff000f3f3000c3c30f3c00c1
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c321t⟩
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  decide +kernel
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 1317432777
noncomputable def c322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f83cf03c83f230f80fc030403c00c3c30f0f0cfd
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c322t⟩
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  decide +kernel
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 3877432777
noncomputable def c323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c0f230f80fe30f00c100c3c3000f0cfd
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c323t⟩
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  decide +kernel
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 7717432777
noncomputable def c324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf30f8f3e3ff40c133f40f200f3cf0ffc033000c3c30fcc033c
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c324t⟩
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  decide +kernel
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 8997432777
noncomputable def c325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff00fcf3f03fc0fc003c00c3c3003c3c3c
noncomputable def c325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf30f8cfe3ff80f203043c133f43f2
noncomputable def c325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c325tl c325tr
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c325t⟩
theorem c325tl_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tl.values = true := by
  decide +kernel
theorem c325tr_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tr.values = true := by
  decide +kernel
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c325tl c325tr (by decide +kernel) c325tl_closed c325tr_closed
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 10277432777
noncomputable def c326t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3f803cf003c833f20c0f800c10c3f4003c000c0f030fc0f00f32
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c326t⟩
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 2) c326t.values = true := by
  decide +kernel
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 14117432777
noncomputable def c327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc0f230f83fe33f00c100c3c3000f0cfd
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c327t⟩
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  decide +kernel
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 15397432777
noncomputable def c328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc0f230f80c100c3c3000f0cfd
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c328t⟩
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  decide +kernel
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 16677432777
noncomputable def c329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc0f230f8cfef0f00c100c3c3000f0cfd
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c329t⟩
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  decide +kernel
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 20517432777
noncomputable def c330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc03f3cfc0ff003c00c3c300fc3c3c
noncomputable def c330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfe3ff83f20f04cfd03c8c3e
noncomputable def c330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c330tl c330tr
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c330t⟩
theorem c330tl_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tl.values = true := by
  decide +kernel
theorem c330tr_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tr.values = true := by
  decide +kernel
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c330tl c330tr (by decide +kernel) c330tl_closed c330tr_closed
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 21797432777
noncomputable def c331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff3cfc0ff3c3c00c3c3000f00fc
noncomputable def c331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfe3ff83f20f04cfd03c8c3e
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c331t⟩
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tl.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tr.values = true := by
  decide +kernel
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 23077432777
noncomputable def c332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83ff30f80f20fc8cfe0307cfcfff003c00c3c30f0f0cfd
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c332t⟩
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  decide +kernel
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 11950880777
noncomputable def c333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303c0fe000fc0303040f200c003c30f0c3e
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c333t⟩
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  decide +kernel
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 24750880777
noncomputable def c334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e3cf00c103c8c3c00c033000f033c
noncomputable def c334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffff0cc3f3cffcc303fbc03fc0c3c3
noncomputable def c334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c334tl c334tr
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c334t⟩
theorem c334tl_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tl.values = true := by
  decide +kernel
theorem c334tr_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tr.values = true := by
  decide +kernel
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c334tl c334tr (by decide +kernel) c334tl_closed c334tr_closed
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 494928777
noncomputable def c335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c8c3e030403000f0c0d
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c335t⟩
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  decide +kernel
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 8302880777
noncomputable def c336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f30fbc03030403000f00f2
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c336t⟩
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  decide +kernel
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 21102880777
noncomputable def c337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f80c103c83f233f03fc00c003c03f0ffc
noncomputable def c337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcc3f0ff8ffef00fc3f
noncomputable def c337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c337tl c337tr
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c337t⟩
theorem c337tl_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tl.values = true := by
  decide +kernel
theorem c337tr_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tr.values = true := by
  decide +kernel
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c337tl c337tr (by decide +kernel) c337tl_closed c337tr_closed
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 750936777
noncomputable def c338tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x400c1000f3f3f0fffc00c3cfc3c3f330ffcc00c30000c3f030ff0c3fcf0
noncomputable def c338tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3333fcccf0330c0f83c3e3f0ccf3cd3ff34f0cd0cc343f0d3f33400f2
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c338t⟩
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tl.values = true := by
  decide +kernel
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tr.values = true := by
  decide +kernel
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 2) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 12590880777
noncomputable def c339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff8f3e33f83f20f040f230f8ffc33f03fc0cf003003c003c03f00c1
noncomputable def c339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcffc3c30f3c3cccf303fff3003ff3300cfc33f3cfc0f
noncomputable def c339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c339tl c339tr
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c339t⟩
theorem c339tl_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tl.values = true := by
  decide +kernel
theorem c339tr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tr.values = true := by
  decide +kernel
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c339tl c339tr (by decide +kernel) c339tl_closed c339tr_closed
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 25390880777
noncomputable def c340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f230f80c10f040f203f0cfc00c03f000f03fc
noncomputable def c340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3f0ff8ffef0cccff
noncomputable def c340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c340tl c340tr
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c340t⟩
theorem c340tl_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tl.values = true := by
  decide +kernel
theorem c340tr_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tr.values = true := by
  decide +kernel
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c340tl c340tr (by decide +kernel) c340tl_closed c340tr_closed
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 1134928777
noncomputable def c341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcfc3330f8f3efcccccd3f3433c00c003c03040f2
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c341t⟩
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  decide +kernel
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 1134936777
noncomputable def c342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3ccf3e03c8c3ef0ccccd030430d0cf00300cc003c0004fcd
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c342t⟩
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  decide +kernel
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 8942880777
noncomputable def c343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3fcf3f0cff33ffcc0f230f833c00c003c0304f3e
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c343t⟩
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  decide +kernel
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 21742880777
noncomputable def c344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e03040f20fc83fc00c003c33f0ffc
noncomputable def c344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0ff8ffef0cccff
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c344t⟩
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tl.values = true := by
  decide +kernel
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tr.values = true := by
  decide +kernel
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 248552777
noncomputable def c345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30303c8c3e030403000f00cd
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c345t⟩
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  decide +kernel
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 10686880777
noncomputable def c346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333c0c3033cf3ef0f833efcf8cf20cc80f20cf00300cc003c0304c3e
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c346t⟩
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  decide +kernel
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 10750880777
noncomputable def c347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c83f20cc80c10f040f20ff033c03f03f000c00f000f0301
noncomputable def c347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfcf033fffe030cccff3fbf3e33f833e30fbc3e3cf8ffe
noncomputable def c347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c347tl c347tr
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c347t⟩
theorem c347tl_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tl.values = true := by
  decide +kernel
theorem c347tr_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tr.values = true := by
  decide +kernel
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c347tl c347tr (by decide +kernel) c347tl_closed c347tr_closed
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 11326880777
noncomputable def c348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f23fc80f20f0433233c80fc0ff003c00c03f00cf00c1
noncomputable def c348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f3c0cffff80f3333ccfef3f8f3ef0f833efcf8ffe
noncomputable def c348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c348tl c348tr
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c348t⟩
theorem c348tl_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tl.values = true := by
  decide +kernel
theorem c348tr_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tr.values = true := by
  decide +kernel
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c348tl c348tr (by decide +kernel) c348tl_closed c348tr_closed
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 11390880777
noncomputable def c349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff230f8cf20cc80f20fc83fc030433c00c003c03f03c1
noncomputable def c349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf03cc0cf333fcfe3ffbf3e0cf8f3e33fbffe
noncomputable def c349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c349tl c349tr
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c349t⟩
theorem c349tl_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tl.values = true := by
  decide +kernel
theorem c349tr_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tr.values = true := by
  decide +kernel
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c349tl c349tr (by decide +kernel) c349tl_closed c349tr_closed
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 14398880777
noncomputable def c350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f80fe0f0c0c100c003c30f00f2
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c350t⟩
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  decide +kernel
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 15038880777
noncomputable def c351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8ffcfff00c1f0f0cfc00c003c30f3cfc
noncomputable def c351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffcffe03f8cfe0ff83f3
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c351t⟩
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tl.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tr.values = true := by
  decide +kernel
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 15422968777
noncomputable def c352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff03c8c3e33f80c130f403c00c3c30f0f0cfd
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c352t⟩
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  decide +kernel
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 18366880777
noncomputable def c353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e3cf00c103c8c3c00c033000f033c
noncomputable def c353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffff0cc3f3cffcc303fbc03fc0c3c3
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c353t⟩
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tl.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tr.values = true := by
  decide +kernel
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 19006880777
noncomputable def c354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e33f80f203043c10fc8cfcf3f003c00c03f003f03fc
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0ffc333ffbffe0fcc0ff
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c354t⟩
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tl.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 4226240777
noncomputable def c355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fcf2c3c8cf2300f0c1c0cb03c00c003c03040f2
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c355t⟩
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  decide +kernel
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 4290288777
noncomputable def c356tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3003400cd00cf000c1033043330cccc33030000c0303000cc0003c
noncomputable def c356tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3f330fcc00c300fcc03cc0f2033c8c03203334cccd003c8ccf2
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c356t⟩
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tl.values = true := by
  decide +kernel
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tr.values = true := by
  decide +kernel
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 2) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 4290376777
noncomputable def c357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf4cc1f3040c100c003cc0f30c1
noncomputable def c357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc03303ccf2c0c80f2c3cbcf2
noncomputable def c357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c357tl c357tr
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c357t⟩
theorem c357tl_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tl.values = true := by
  decide +kernel
theorem c357tr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tr.values = true := by
  decide +kernel
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c357tl c357tr (by decide +kernel) c357tl_closed c357tr_closed
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 4290384777
noncomputable def c358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff3cb0f233c8c03c0c803dc0f40c100c003cc3040f2
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c358t⟩
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  decide +kernel
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 4376640777
noncomputable def c359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c13304c01f0040c1c0f000100c303000f3001
noncomputable def c359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03f00e300cc0f33cbcf2c0c80f2c3c800e
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c359t⟩
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tl.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tr.values = true := by
  decide +kernel
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 4408640777
noncomputable def c360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8cc1f3040c100c003cc0f30c1
noncomputable def c360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc03303c03ec3c8cf2f3cb03e
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c360t⟩
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tl.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tr.values = true := by
  decide +kernel
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 4546288777
noncomputable def c361tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c8c0f20c33730cd300c8c33cf0cf0003c000c0f03000cf000c1
noncomputable def c361tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30ffcc3c300fcc03c330f3f3cbfcf2033c83cf2cf3cb3033
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c361t⟩
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tl.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tr.values = true := by
  decide +kernel
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 2) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 4546296777
noncomputable def c362tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3004033c30cf3c33c30cc3c330000c0f03000cc0003c
noncomputable def c362tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcc10f3073cc13f30400c1cf004fc01ff0040cc1
noncomputable def c362tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15361) c362tll c362tlr
noncomputable def c362trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf2003c8c0f2f03cb30cd30c37c30d0c334c032
noncomputable def c362trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f30fcc03c330f3cc3f3033cf3c8fcf2ff3c8300f
noncomputable def c362tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c362trl c362trr
noncomputable def c362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c362tl c362tr
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c362t⟩
theorem c362tll_closed : every (GhostNGram.checkLocal c362M c362S 2) c362tll.values = true := by
  decide +kernel
theorem c362tlr_closed : every (GhostNGram.checkLocal c362M c362S 2) c362tlr.values = true := by
  decide +kernel
theorem c362tl_closed : every (GhostNGram.checkLocal c362M c362S 2) c362tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15361) c362tll c362tlr (by decide +kernel) c362tll_closed c362tlr_closed
theorem c362trl_closed : every (GhostNGram.checkLocal c362M c362S 2) c362trl.values = true := by
  decide +kernel
theorem c362trr_closed : every (GhostNGram.checkLocal c362M c362S 2) c362trr.values = true := by
  decide +kernel
theorem c362tr_closed : every (GhostNGram.checkLocal c362M c362S 2) c362tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c362trl c362trr (by decide +kernel) c362trl_closed c362trr_closed
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 2) c362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c362tl c362tr (by decide +kernel) c362tl_closed c362tr_closed
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 4546312777
noncomputable def c363t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fcc3cc3303cb0f2303f0c1333403c00c3c300307032
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c363t⟩
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  decide +kernel
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 4872640777
noncomputable def c364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf203070c1c0cb0fc00c003c03f0001
noncomputable def c364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf30ccc0f333fff20fcb3f23fcb00e
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c364t⟩
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tl.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tr.values = true := by
  decide +kernel
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 4879040777
noncomputable def c365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f07fc1c3043c1cf040fcc3f30f000c00f000f00c1
noncomputable def c365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf00ccc33303cff2ffc83f203cb0f2cfcb00e
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c365t⟩
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tl.values = true := by
  decide +kernel
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tr.values = true := by
  decide +kernel
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 4888640777
noncomputable def c366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc1c0cb0c1f0040c133040fcc3f003c00c3030c0f0c01
noncomputable def c366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0fc038c33f03f3f23fcbcf2c3c8cf20fcbff2
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c366t⟩
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tl.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tr.values = true := by
  decide +kernel
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 4895040777
noncomputable def c367tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30403c130ff0ccfc0f3f0cffc0c3f000fc303f0003c000c00cf0030f00cfc
noncomputable def c367tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0c38cf0ef303bc00e33038c30e0ffc803f20cfc8cf32330c8c332003c8c00e
noncomputable def c367tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c367tll c367tlr
noncomputable def c367trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cccc0f333f0cc3c33cf0cf3333cc0cfcfce0c0cc03cef033bcccef0f38f033
noncomputable def c367trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cf3ff3c3ccf0c33cf0cf3f33f3ff30c03f3cf33fccf30f3ccfcc3c0f
noncomputable def c367tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212787) c367trl c367trr
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249614) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3300), c367t⟩
theorem c367tll_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tll.values = true := by
  decide +kernel
theorem c367tlr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tlr.values = true := by
  decide +kernel
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c367tll c367tlr (by decide +kernel) c367tll_closed c367tlr_closed
theorem c367trl_closed : every (GhostNGram.checkLocal c367M c367S 2) c367trl.values = true := by
  decide +kernel
theorem c367trr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367trr.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212787) c367trl c367trr (by decide +kernel) c367trl_closed c367trr_closed
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 2) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249614) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 4904640777
noncomputable def c368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303203c8cc103070c1f3040fcc3f003c00c3030c0f0c01
noncomputable def c368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf30ccc0ff03cff2ffc83f233cbcf2cfcb03e
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c368t⟩
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tl.values = true := by
  decide +kernel
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tr.values = true := by
  decide +kernel
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 4920640777
noncomputable def c369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f23307cc1c0cb0fc030703c00c003c03f30c1
noncomputable def c369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cc33303fc0f3fcbff2f3c83f2cfcb03e
noncomputable def c369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c369tl c369tr
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c369t⟩
theorem c369tl_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tl.values = true := by
  decide +kernel
theorem c369tr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tr.values = true := by
  decide +kernel
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c369tl c369tr (by decide +kernel) c369tl_closed c369tr_closed
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 4927040777
noncomputable def c370tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f203fc8c032003040fc1003c803fc0cff0003c000c00ff0303f00ffc
noncomputable def c370tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf0ff3c300f03fcc3ff33c33f30333c3cc0ffe303f8c3fe33ff833f3
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245822) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c370t⟩
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tl.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tr.values = true := by
  decide +kernel
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 2) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245822) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 4930288777
noncomputable def c371tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333400c103304c0cdcccc0003c000c003300ccc0033c
noncomputable def c371tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc3c300fcc03c330f033c8ccf2300c800f2303cb3033
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c371t⟩
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tl.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tr.values = true := by
  decide +kernel
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 2) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 4930312777
noncomputable def c372tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c80ccd33334c032003040cc1000c0003c00cf0c0cd
noncomputable def c372tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc3c300fcc03c330f00ccc3333033c8ccf2cc0cf3333
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c372t⟩
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tl.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tr.values = true := by
  decide +kernel
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 2) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 5016640777
noncomputable def c373tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc01c0f00fcc3f30f000c303003c003c
noncomputable def c373tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1c304cc1f307f010c073013c040c1
noncomputable def c373tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c373tll c373tlr
noncomputable def c373trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f233cbcf20fc80f23f07fc1c0cb0f2
noncomputable def c373trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf303fc0f333f0ceffcb00e0338c33
noncomputable def c373tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c373trl c373trr
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c373t⟩
theorem c373tll_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tll.values = true := by
  decide +kernel
theorem c373tlr_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tlr.values = true := by
  decide +kernel
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c373tll c373tlr (by decide +kernel) c373tll_closed c373tlr_closed
theorem c373trl_closed : every (GhostNGram.checkLocal c373M c373S 1) c373trl.values = true := by
  decide +kernel
theorem c373trr_closed : every (GhostNGram.checkLocal c373M c373S 1) c373trr.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c373trl c373trr (by decide +kernel) c373trl_closed c373trr_closed
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 5048640777
noncomputable def c374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf2ff07032cf07cc10f04fc1c3070fc030703c00c003c03f0cc1
noncomputable def c374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf303f0fe30cfc0fc0f8ff2ffc83f233cbcf2cfc80fe
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c374t⟩
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tl.values = true := by
  decide +kernel
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tr.values = true := by
  decide +kernel
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 5077440777
noncomputable def c375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c304cc1f30703c00c303000f00c1
noncomputable def c375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf303fc0f033c00ec3c8cf2f3c8c33
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c375t⟩
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tl.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tr.values = true := by
  decide +kernel
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 5506288777
noncomputable def c376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0fcc0c0f2c00f0c3030403c0cf033000c0c303cc00cd
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c376t⟩
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  decide +kernel
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 5506304777
noncomputable def c377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f330cc0fcc0c0f2c00f0c3033433c0304f3000c0c3000f0332
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c377t⟩
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  decide +kernel
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 5506312777
noncomputable def c378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0fcc0f0030c0f0c3033433c0304f3000c0c3000f00f2
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c378t⟩
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  decide +kernel
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part096

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part096
noncomputable def c379M : Machine 4 := unpackMachine4 5506368777
noncomputable def c379tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x20a80014ba87b200052ea20a852f3ba882a13bceea1ec84ef3ba87b214bceea00021af348c00093bcd2300004ef3180000000006000001af31800008000123000252f348c
noncomputable def c379tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ecc4ef34dc82b14bcd371ecc1af34dc7b1e0052ec20ac1af34dc82b13bcd3720a7d2f3bb07b1f4bceec1ec7cef3bb0001f3bceec20a7cef3bb0001f4bceec20a78014bb0
noncomputable def c379tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2013293488) c379tlll c379tllr
noncomputable def c379tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x150502979bd64140a5e6f54f65e779bd641579de6f40f65e779bd63d979de6f400000d79bd000179de6f4000000320182b00051371ecc00144dc0001798c8055055e779bd
noncomputable def c379tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x18f60297c4100000025e480f60297c4154140a5f1059050297c4153d80a5f1040f65e77c4153d979df1055055e77c4153d80a5e6f58f602979bd641579df1058f65e77c41
noncomputable def c379tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66037840317) c379tlrl c379tlrr
noncomputable def c379tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2116432114908) c379tll c379tlr
noncomputable def c379trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x15050000a1b6414000286d8f602897e203d80a25f894f602897e203d80000c0d8f65e697e254140a25f880f65e697e2541579a5f899055e697e253d979a5f8990502897e2
noncomputable def c379trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x150500d784f6414035e13e0a78014627829f4bcd89dec7d2f36277b1e005189e0a7cef36277b1f3bcd89dec79af3627001e6bcd89e0a79af3627001f3bcd89c007d2f3627
noncomputable def c379trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2013267495) c379trll c379trlr
noncomputable def c379trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x18f6029784f5414000294c0f6029784f54140a5e13d905029784f53d80a5e13c0f65e7784f53d979de13d5055e7784f53d8035e13d8f600d784f641579de13d8f65e7784f
noncomputable def c379trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x82a0005157dec8001455f7b213bcd57e0a852f355f7b214bcd57e0a81af355f7b206bcd57e0a8000655f53d8000294d8f60000a537b20001957e0a84ef355f
noncomputable def c379trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1719329098323) c379trrl c379trrr
noncomputable def c379tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66036004943) c379trl c379trr
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98998162) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x297bcee035c00a52f39de66bcc0030000), (unpackWindows 11 3 5 0xf6420a83d8f829e003d8f629ec03d8c8295050000), c379t⟩
theorem c379tlll_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tlll.values = true := by
  decide +kernel
theorem c379tllr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tllr.values = true := by
  decide +kernel
theorem c379tll_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2013293488) c379tlll c379tllr (by decide +kernel) c379tlll_closed c379tllr_closed
theorem c379tlrl_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tlrl.values = true := by
  decide +kernel
theorem c379tlrr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tlrr.values = true := by
  decide +kernel
theorem c379tlr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66037840317) c379tlrl c379tlrr (by decide +kernel) c379tlrl_closed c379tlrr_closed
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2116432114908) c379tll c379tlr (by decide +kernel) c379tll_closed c379tlr_closed
theorem c379trll_closed : every (GhostNGram.checkLocal c379M c379S 2) c379trll.values = true := by
  decide +kernel
theorem c379trlr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379trlr.values = true := by
  decide +kernel
theorem c379trl_closed : every (GhostNGram.checkLocal c379M c379S 2) c379trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2013267495) c379trll c379trlr (by decide +kernel) c379trll_closed c379trlr_closed
theorem c379trrl_closed : every (GhostNGram.checkLocal c379M c379S 2) c379trrl.values = true := by
  decide +kernel
theorem c379trrr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379trrr.values = true := by
  decide +kernel
theorem c379trr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1719329098323) c379trrl c379trrr (by decide +kernel) c379trrl_closed c379trrr_closed
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66036004943) c379trl c379trr (by decide +kernel) c379trl_closed c379trr_closed
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 2) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98998162) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 5506392777
noncomputable def c380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3f3c3303f0c3c00f3030f0c0fd0cf00c13cc003030c033000f00f2
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c380t⟩
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  decide +kernel
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 5653440777
noncomputable def c381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f303b003f00cc3200c003c03040f2
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c381t⟩
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  decide +kernel
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 5826296777
noncomputable def c382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c1c3043c1fc073013c040c1c3f003c03f00f000c0c30c3c0301
noncomputable def c382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf303cccfc0cfff200cf00fcfcb0f20fcb0cdff040cd03c8ff2
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c382t⟩
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tl.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tr.values = true := by
  decide +kernel
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 5826368777
noncomputable def c383tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ec856f3ba882a001d6ea1ec84ef3ba800095bcd2320a84ef3ba882a15bceea000056f318000080001231ec38000180000000006020a3800018000013bcc6000024ef348c
noncomputable def c383tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7b313bcd3720ac56f34dc829e01d6ec1ec78075bb082b13bcd3720a7d6f3bb07b1f5bceec1ec7cef3bb0001f3bceec20a7cef3bb0001f5bceec00078075bb0
noncomputable def c383tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2115271875496) c383tlll c383tllr
noncomputable def c383tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x541579de6f59055e779bd53d8000ea758f60003a9d000179de6f55050003a9d6414000ea74000000320182b001d5371ecc00754dc0001798c8040f60003a9d
noncomputable def c383tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3d979df1054f65e77c4163d83ade6f55055e77c41641579df1059050eb79bd03d83ade6f40000eb79bd53d979de6f58f65e779bd54143ade6f54f60eb79bd
noncomputable def c383tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66134178237) c383tlrl c383tlrr
noncomputable def c383tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2116436309212) c383tll c383tlr
noncomputable def c383trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x53d979a5f898f65e697e2541579a5f899055e697e203d979a5f898f60eb7c4100000025e480f60eb7c4154143adf1059050eb7c4153d83adf1040005e69792
noncomputable def c383trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1f3bcd89e0a7cef362782a0000143dec8000050f001e000189d505000038364140000e0d4f60ea97e264143aa5f880f60ea97e263d83aa5f880f60000383
noncomputable def c383trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1444466563042) c383trll c383trlr
noncomputable def c383trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x54143ade13d9050eb784f03d979de13d4f65e7784f63d979de13dec78075627541579de13dec7d6f3627001f5bcd89e0a7d6f3627829e01d589d9055e7784f
noncomputable def c383trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x82a001d557dec8007555f7b213bcd57e0a856f355f7b215bcd57d4f6000385763d8000e15d505000385753d83ade13d8f60eb784f6414000e15e0a84ef355f
noncomputable def c383trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66050553935) c383trrl c383trrr
noncomputable def c383tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2115219961383) c383trl c383trr
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1715401620545) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3adef3b8075ade73bcc0018000), (unpackWindows 11 3 5 0xf6420a83d8f829e003d8f629ec03d8c8295050000), c383t⟩
theorem c383tlll_closed : every (GhostNGram.checkLocal c383M c383S 2) c383tlll.values = true := by
  decide +kernel
theorem c383tllr_closed : every (GhostNGram.checkLocal c383M c383S 2) c383tllr.values = true := by
  decide +kernel
theorem c383tll_closed : every (GhostNGram.checkLocal c383M c383S 2) c383tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2115271875496) c383tlll c383tllr (by decide +kernel) c383tlll_closed c383tllr_closed
theorem c383tlrl_closed : every (GhostNGram.checkLocal c383M c383S 2) c383tlrl.values = true := by
  decide +kernel
theorem c383tlrr_closed : every (GhostNGram.checkLocal c383M c383S 2) c383tlrr.values = true := by
  decide +kernel
theorem c383tlr_closed : every (GhostNGram.checkLocal c383M c383S 2) c383tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66134178237) c383tlrl c383tlrr (by decide +kernel) c383tlrl_closed c383tlrr_closed
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 2) c383tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2116436309212) c383tll c383tlr (by decide +kernel) c383tll_closed c383tlr_closed
theorem c383trll_closed : every (GhostNGram.checkLocal c383M c383S 2) c383trll.values = true := by
  decide +kernel
theorem c383trlr_closed : every (GhostNGram.checkLocal c383M c383S 2) c383trlr.values = true := by
  decide +kernel
theorem c383trl_closed : every (GhostNGram.checkLocal c383M c383S 2) c383trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1444466563042) c383trll c383trlr (by decide +kernel) c383trll_closed c383trlr_closed
theorem c383trrl_closed : every (GhostNGram.checkLocal c383M c383S 2) c383trrl.values = true := by
  decide +kernel
theorem c383trrr_closed : every (GhostNGram.checkLocal c383M c383S 2) c383trrr.values = true := by
  decide +kernel
theorem c383trr_closed : every (GhostNGram.checkLocal c383M c383S 2) c383trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66050553935) c383trrl c383trrr (by decide +kernel) c383trrl_closed c383trrr_closed
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 2) c383tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2115219961383) c383trl c383trr (by decide +kernel) c383trl_closed c383trr_closed
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 2) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1715401620545) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 5826376777
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff040fd0f073c13f070fc030403c00c0c3003f30c1
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfc0cf00f303cff2ffc83f203cb0f2cfc8033
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 5826384777
noncomputable def c385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f203f70fd03c80c100c0c3000f30c1
noncomputable def c385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc03cc0f333c033cfc8ff2ffcb033
noncomputable def c385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c385tl c385tr
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c385t⟩
theorem c385tl_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tl.values = true := by
  decide +kernel
theorem c385tr_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tr.values = true := by
  decide +kernel
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c385tl c385tr (by decide +kernel) c385tl_closed c385tr_closed
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 6146288777
noncomputable def c386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0fcfccc0fcccc0f2c0cf0f3030403c0cf0cf000c03303fc03cd
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c386t⟩
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  decide +kernel
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 6146304777
noncomputable def c387tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x311e00095ec8c5c00277831170009de08c7800257b00088009db800000000600002000058c00009dcea71d860009de0
noncomputable def c387tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9dd8e08000013bb450001b9d4e0b118813be390000000c804eec013be318c6204ef8e5d88813be39
noncomputable def c387tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2030982698476) c387tll c387tlr
noncomputable def c387trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x23170000c27c330000120e2ec00004837618000309ceec012b8f28c6204ae3cb118812b8f2762204ae3c81170000483
noncomputable def c387trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3bb000259bc003a773757000e04ee76dd88800972f00220001cbe318800972fc4620025cbc077013bc4f
noncomputable def c387tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3373428378663) c387trl c387trr
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 47250) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x2769dcc0048000), (unpackWindows 11 3 5 0x7761d88e2318c620047117462e01dcec300038000), c387t⟩
theorem c387tll_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tll.values = true := by
  decide +kernel
theorem c387tlr_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tlr.values = true := by
  decide +kernel
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2030982698476) c387tll c387tlr (by decide +kernel) c387tll_closed c387tlr_closed
theorem c387trl_closed : every (GhostNGram.checkLocal c387M c387S 2) c387trl.values = true := by
  decide +kernel
theorem c387trr_closed : every (GhostNGram.checkLocal c387M c387S 2) c387trr.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3373428378663) c387trl c387trr (by decide +kernel) c387trl_closed c387trr_closed
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 2) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 47250) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 6146312777
noncomputable def c388tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x6530001d371efc00074dca3f0001d3728f61ef1bd003d87bc6f41ef61ef1bd003f0001d371ef60007bd06514001ef400f60007bd00009791d23000000001800001791c600002000048c001e001eec28f60007bd0
noncomputable def c388tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3de4f68f7de37c31651f78df0c40f7de37c31651e03df0c4007de37c317bdf78df0c5ef780f7c31001e03df0c40f780f7c310001238c805efc1ef14dca3f07bc537000000032017b2803df0a68f780f7c31
noncomputable def c388tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 67678180572) c388tll c388tlr
noncomputable def c388trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7bc8e0e8aa00003837b280000e0d947de297e27bdf78a5f8a8f7de297e203d80000e0c007de297e2651e03a5f89eca00e97e27bde03a5f8800048e9792001e03a5f880f780e97e2a3de03a5f880f7de297e2
noncomputable def c388trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1eca000755f7bd803de91deca00f78cb7bde7bc589c007de4762703de7bc589e8f79ef1627a3de001d89c0f780076277bde001d89c0f61ef2a1f7bd8000287e8f60000a1f001e000189d9478007627
noncomputable def c388tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1736508967455) c388trl c388trr
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 38802) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x7b9ef23de3791c0038000), (unpackWindows 11 3 5 0xf651947d1ef7bde07bc007d1ec7bd807b19450000), c388t⟩
theorem c388tll_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tll.values = true := by
  decide +kernel
theorem c388tlr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tlr.values = true := by
  decide +kernel
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 67678180572) c388tll c388tlr (by decide +kernel) c388tll_closed c388tlr_closed
theorem c388trl_closed : every (GhostNGram.checkLocal c388M c388S 2) c388trl.values = true := by
  decide +kernel
theorem c388trr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388trr.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1736508967455) c388trl c388trr (by decide +kernel) c388trl_closed c388trr_closed
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 2) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 38802) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 6146368777
noncomputable def c389tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xfc00074dc7bf0001d3700f60007bd07bd8001ef420f60007bd000087bcd2300078007bb0000000006000001ef3180000800012319050007bd0
noncomputable def c389tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3de6f5ef780f7c3183de03df0c590780f7c317b2003df0a400780f7c316430001d37000000032010001798c8040f780f7c31
noncomputable def c389tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2266669020380) c389tll c389tlr
noncomputable def c389trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7b280000e0dec800e97e203d80000e0e0aa00003837bde03a5f8a0f780e97e2000179a5e4800780e97e203de03a5f8990780e97e2
noncomputable def c389trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7b20001d57d9078007627001e7bcd89c0f600f784f03de001d89def780076277bd8000287e0f60000a1f001e000189e0f78007627
noncomputable def c389tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1719329098271) c389trl c389trr
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 38802) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ee7bcc0038000), (unpackWindows 11 3 5 0xf641907c1ef7bde07bc007c1ec7bd807b19050000), c389t⟩
theorem c389tll_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tll.values = true := by
  decide +kernel
theorem c389tlr_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tlr.values = true := by
  decide +kernel
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2266669020380) c389tll c389tlr (by decide +kernel) c389tll_closed c389tlr_closed
theorem c389trl_closed : every (GhostNGram.checkLocal c389M c389S 2) c389trl.values = true := by
  decide +kernel
theorem c389trr_closed : every (GhostNGram.checkLocal c389M c389S 2) c389trr.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1719329098271) c389trl c389trr (by decide +kernel) c389trl_closed c389trr_closed
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 2) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 38802) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 6146384777
noncomputable def c390tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c10030700c1303f000fcc03f3c0fccc3c3c0f00c3c300f0000c000f0303c0003c
noncomputable def c390tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcb03f2003c8c3fdf0ff700f200ff4f3c1fcf0433c130f07c3c1ccf0703fd
noncomputable def c390tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197569) c390tll c390tlr
noncomputable def c390trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30033fffc80033cffcbcff20ffc8fff2c3fcbf3f203fcb33f2f0fc833f23cfc8cff2
noncomputable def c390trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3ff3cf0cf3cf0cffc33f33cf0c33cc0cff033fc00fc003cc00f0c03f30cf
noncomputable def c390tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c390trl c390trr
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c390t⟩
theorem c390tll_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tll.values = true := by
  decide +kernel
theorem c390tlr_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tlr.values = true := by
  decide +kernel
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197569) c390tll c390tlr (by decide +kernel) c390tll_closed c390tlr_closed
theorem c390trl_closed : every (GhostNGram.checkLocal c390M c390S 2) c390trl.values = true := by
  decide +kernel
theorem c390trr_closed : every (GhostNGram.checkLocal c390M c390S 2) c390trr.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c390trl c390trr (by decide +kernel) c390trl_closed c390trr_closed
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 2) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 6146392777
noncomputable def c391tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xfc00074dc7bf0001d3700f60007bd07bd8001ef420f60007bd00009799d2300078007bb0000000006000005e67180000800012329050007bd0
noncomputable def c391tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf79bd00000025e49ef780f7c3183de03df0c690780f7c31652003df0a400780f7c31a430001d37000000032010001338c8040f780f7c31
noncomputable def c391tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2266669020380) c391tll c391tlr
noncomputable def c391trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ef3383a414000287c0f6000038382a80000e0deca000038383de03a5f8a90780e97e2001e03a5f880f780e97e27bde03a5f8994800e97e2
noncomputable def c391trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6520001d57e9078007627001f799d89deca00f784f03de001d89def7800762783d8000287c0f61ef3a1f001e000189e0f78007627
noncomputable def c391tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2127619426847) c391trl c391trr
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 80648082) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf73de7799c0038000), (unpackWindows 12 3 5 0x7b28ca42907c1ef7bde07bc007c1ec7bd807b29050000), c391t⟩
theorem c391tll_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tll.values = true := by
  decide +kernel
theorem c391tlr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tlr.values = true := by
  decide +kernel
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2266669020380) c391tll c391tlr (by decide +kernel) c391tll_closed c391tlr_closed
theorem c391trl_closed : every (GhostNGram.checkLocal c391M c391S 2) c391trl.values = true := by
  decide +kernel
theorem c391trr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391trr.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2127619426847) c391trl c391trr (by decide +kernel) c391trl_closed c391trr_closed
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 2) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 80648082) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 9090304777
noncomputable def c392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303cc03f00c0f230cbc32c3c8032003700d030403000f3001c307032
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c392t⟩
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  decide +kernel
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 14082288777
noncomputable def c393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfcfcd0304ccd03cbff000f3f3000c3c30f3c033c
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c393t⟩
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  decide +kernel
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 14082296777
noncomputable def c394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc0f230fcccd030430d3f3433cffc003cfcc0030f0c0330f3c0001
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c394t⟩
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  decide +kernel
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 14085504777
noncomputable def c395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccdff04ccd0f070fc0304fc1f0f003cc0f00f000c3c30c3c00fc
noncomputable def c395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30fcccef33bc3f3c3bff20c383f233cbcf23fcbf0e
noncomputable def c395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c395tl c395tr
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c395t⟩
theorem c395tl_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tl.values = true := by
  decide +kernel
theorem c395tr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tr.values = true := by
  decide +kernel
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c395tl c395tr (by decide +kernel) c395tl_closed c395tr_closed
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 14088704777
noncomputable def c396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f20c380c100c3c3000f0ccd
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c396t⟩
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  decide +kernel
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 14091904777
noncomputable def c397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f20c380c100c3c3000f0ccd
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c397t⟩
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  decide +kernel
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 14101504777
noncomputable def c398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f03c8ccd3f3430e0cf3ff000f3f3000c3c30f3c00c1
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c398t⟩
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  decide +kernel
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 14104704777
noncomputable def c399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc30e30fcfcd0304ccd03c833cffc003cfcc0030f0c0330f3c0001
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c399t⟩
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  decide +kernel
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 14120704777
noncomputable def c400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334cc1f30703c00c3c3000f00c1
noncomputable def c400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fff3e30fc33e03c8cf2f3c8f3e
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c400t⟩
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tl.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tr.values = true := by
  decide +kernel
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 14123904777
noncomputable def c401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f3cfbcf20cfbf3e03c8ccdf33403c00c3c300304cf2
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c401t⟩
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  decide +kernel
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 14133504777
noncomputable def c402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfc0ff3f3cf0f033c03f3cf0ffc3f3000c3c3003c003c
noncomputable def c402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcc3f33f8ffe3cfc0f20fc8ccd03043c13f3433e
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c402t⟩
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tl.values = true := by
  decide +kernel
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tr.values = true := by
  decide +kernel
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 14136704777
noncomputable def c403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f03c8ccd3f3433e0cf3ff000f3f3000c3c30f3c00c1
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c403t⟩
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  decide +kernel
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 14139904777
noncomputable def c404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f03c8ccd3f3433e0cf3ff000f3f3000c3c30f3c00c1
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c404t⟩
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  decide +kernel
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 14466312777
noncomputable def c405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3fc3ff000f0cf000c3c30fcc3cf0
noncomputable def c405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcc3f0cfc0f233343cd3f34303
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c405t⟩
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tl.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tr.values = true := by
  decide +kernel
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 14530312777
noncomputable def c406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0ff0ffc003cfcc0cf000c3c300cc3cf0
noncomputable def c406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0c0cc3f0cfcfcd0304ccd0f340f2
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c406t⟩
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tl.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tr.values = true := by
  decide +kernel
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 15170312777
noncomputable def c407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3fc3ff000f0cf000c3c30fcc3cf0
noncomputable def c407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcc3f0cfc0f233343cd3f34333
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c407t⟩
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tl.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tr.values = true := by
  decide +kernel
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 15234312777
noncomputable def c408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3fc3ff000f0cf000c3c30fcc3cf0
noncomputable def c408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcc3f0cfc0f233343cd3f34333
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c408t⟩
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tl.values = true := by
  decide +kernel
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tr.values = true := by
  decide +kernel
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 15298312777
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307ff000f033c33c3cf000c3c30fcc0ff0
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0fccc3f0cfc3330f34fcd03c80f3
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 14111168777
noncomputable def c410tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcfff3c3c03f3cfc0fc0ff000c3c3033c003c
noncomputable def c410tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcfce30fc33f03c83f20f04cfd0ff4cce
noncomputable def c410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c410tl c410tr
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c410t⟩
theorem c410tl_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tl.values = true := by
  decide +kernel
theorem c410tr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tr.values = true := by
  decide +kernel
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c410tl c410tr (by decide +kernel) c410tl_closed c410tr_closed
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 14111176777
noncomputable def c411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03040fcf3f03fc3fc003c00c3c3033c3c3c
noncomputable def c411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3f0cfccff0fc8cce33f43fd03c8fce
noncomputable def c411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c411tl c411tr
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c411t⟩
theorem c411tl_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tl.values = true := by
  decide +kernel
theorem c411tr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tr.values = true := by
  decide +kernel
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c411tl c411tr (by decide +kernel) c411tl_closed c411tr_closed
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 14085592777
noncomputable def c412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf203c8cf233f7cfc0307cfdc3f3c3c03f003c00c3c30c0f0cfc
noncomputable def c412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ffff383ce3f38cce3fcbff2f338c3f
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c412t⟩
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tl.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tr.values = true := by
  decide +kernel
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 14101592777
noncomputable def c413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfcffc003c0cf3f3000c3c300cc3cf0
noncomputable def c413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3f3cfc0f20304cfd3ff43ce
noncomputable def c413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c413tl c413tr
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c413t⟩
theorem c413tl_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tl.values = true := by
  decide +kernel
theorem c413tr_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tr.values = true := by
  decide +kernel
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c413tl c413tr (by decide +kernel) c413tl_closed c413tr_closed
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 14117592777
noncomputable def c414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc0f20ff8c3f33f00c100c3c3000f0cfd
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c414t⟩
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  decide +kernel
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 14120792777
noncomputable def c415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc0f20ff8c3f33f00c100c3c3000f0cfd
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c415t⟩
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  decide +kernel
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 14127192777
noncomputable def c416tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf233f80c133f7cfdf0f0cfc00c3c3000f3cfc
noncomputable def c416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff30ffc3f0ff8ffefff8cff
noncomputable def c416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c416tl c416tr
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c416t⟩
theorem c416tl_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tl.values = true := by
  decide +kernel
theorem c416tr_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tr.values = true := by
  decide +kernel
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c416tl c416tr (by decide +kernel) c416tl_closed c416tr_closed
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 14133592777
noncomputable def c417tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc00f3c3c00c3c300fc00fc
noncomputable def c417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffcffe30fccff0fc8cfe0f04cfd03c83fe
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c417t⟩
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tl.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tr.values = true := by
  decide +kernel
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 1) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 14139992777
noncomputable def c418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f3f0ffcfff3c3c00c3c3000f0cfc
noncomputable def c418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fccff0ffc3fe03c83f233f8ffe
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c418t⟩
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tl.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tr.values = true := by
  decide +kernel
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 17045440777
noncomputable def c419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c32fcc8f3cfcf00c130f3c3c00c033000f033c
noncomputable def c419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcffcc330ffc3ff33bc03f3c80ce333bf03
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c419t⟩
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tl.values = true := by
  decide +kernel
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tr.values = true := by
  decide +kernel
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 17055040777
noncomputable def c420tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c8cf20307c32fcc833c3cf0c3c00c003cf0f3f3c
noncomputable def c420tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f30ffc3f0cfc303fc0fcce0338ccef00fcc3
noncomputable def c420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c420tl c420tr
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c420t⟩
theorem c420tl_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tl.values = true := by
  decide +kernel
theorem c420tr_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tr.values = true := by
  decide +kernel
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c420tl c420tr (by decide +kernel) c420tl_closed c420tr_closed
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 17077440777
noncomputable def c421tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc10f04ffcf3f03fcfff3c3c03f003c00c03f030f0cfc
noncomputable def c421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffc033ffbffe30fccfef3fbc3e03c83f203f83fe
noncomputable def c421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c421tl c421tr
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c421t⟩
theorem c421tl_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tl.values = true := by
  decide +kernel
theorem c421tr_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tr.values = true := by
  decide +kernel
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c421tl c421tr (by decide +kernel) c421tl_closed c421tr_closed
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 17087040777
noncomputable def c422tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf033c3cf0c3c00c033000f3c3c
noncomputable def c422tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fbc3efcfbcf2f0cbf3203cbff2
noncomputable def c422tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c422tll c422tlr
noncomputable def c422trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0fcc30f0fc03f3f8ffefffbf03
noncomputable def c422trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0fcf3ffcffcff
noncomputable def c422tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c422trl c422trr
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c422t⟩
theorem c422tll_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tll.values = true := by
  decide +kernel
theorem c422tlr_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tlr.values = true := by
  decide +kernel
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c422tll c422tlr (by decide +kernel) c422tll_closed c422tlr_closed
theorem c422trl_closed : every (GhostNGram.checkLocal c422M c422S 1) c422trl.values = true := by
  decide +kernel
theorem c422trr_closed : every (GhostNGram.checkLocal c422M c422S 1) c422trr.values = true := by
  decide +kernel
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c422trl c422trr (by decide +kernel) c422trl_closed c422trr_closed
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 17173440777
noncomputable def c423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf2f3cbc32fcf00c1fccbc3c0cf003c00c033030f0f3c
noncomputable def c423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfcc3ffc0fcc3f0fcccef33bf0ef038f0e033bc03
noncomputable def c423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c423tl c423tr
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c423t⟩
theorem c423tl_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tl.values = true := by
  decide +kernel
theorem c423tr_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tr.values = true := by
  decide +kernel
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c423tl c423tr (by decide +kernel) c423tl_closed c423tr_closed
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 17205440777
noncomputable def c424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf07c323ff3ffc0304cfcf3f003c00c03f003f03fc
noncomputable def c424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3fffffef00cc3ff3f83fe0fc8c3ef0f8ffe
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c424t⟩
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tl.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tr.values = true := by
  decide +kernel
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 17346296777
noncomputable def c425tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x233d638d62d38003d2500223d638d400063937110000000c8040006398201045a01eb075b5b8e739e86d6e000e7a1b5b80739e8001dac71730000000018069d20000600002000058c0009ac72781b5bce739e8
noncomputable def c425tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8b6b39eaf8e2da807abe38b6a39eaf8c00880006af045b3d62bca2d380004830023ac71abc000638b8ba045a0000e08000000b8928b6a39cf5741168e7ac55045b39eb1562da8073d5d8b6b39cf5741168f58af2
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 112315461) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1ac7273d0e7a00f53d607ac4e731ce601cc0018000), (unpackWindows 5 3 5 0x45b5002208b62d38000), c425t⟩
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 2) c425tl.values = true := by
  decide +kernel
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 2) c425tr.values = true := by
  decide +kernel
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 2) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 112315461) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 17346312777
noncomputable def c426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3ff3cbc33f0fc0f2f337c320304030f0c003c3334cf2
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c426t⟩
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  decide +kernel
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 17685440777
noncomputable def c427tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc0cf0f3cfcf0c3c00c033000f3c3c
noncomputable def c427tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc80f2f3cbc323ff3ffc0307f32
noncomputable def c427tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c427tll c427tlr
noncomputable def c427trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccfceff3bccefc380ce33383ce
noncomputable def c427trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3ff3cfff330fcf3f
noncomputable def c427tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c427trl c427trr
noncomputable def c427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c427tl c427tr
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c427t⟩
theorem c427tll_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tll.values = true := by
  decide +kernel
theorem c427tlr_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tlr.values = true := by
  decide +kernel
theorem c427tl_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c427tll c427tlr (by decide +kernel) c427tll_closed c427tlr_closed
theorem c427trl_closed : every (GhostNGram.checkLocal c427M c427S 1) c427trl.values = true := by
  decide +kernel
theorem c427trr_closed : every (GhostNGram.checkLocal c427M c427S 1) c427trr.values = true := by
  decide +kernel
theorem c427tr_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c427trl c427trr (by decide +kernel) c427trl_closed c427trr_closed
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c427tl c427tr (by decide +kernel) c427tl_closed c427tr_closed
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 17695040777
noncomputable def c428tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffc0cf00fc00c00f000f0cfc
noncomputable def c428tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff2f3c83f23fc80f20f07c32fcc8cf2
noncomputable def c428tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c428tll c428tlr
noncomputable def c428trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f0cc333fcccfcefc3bcce0f3bfce
noncomputable def c428trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3f30ffc3f0cfff3f
noncomputable def c428tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c428trl c428trr
noncomputable def c428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c428tl c428tr
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c428t⟩
theorem c428tll_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tll.values = true := by
  decide +kernel
theorem c428tlr_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tlr.values = true := by
  decide +kernel
theorem c428tl_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c428tll c428tlr (by decide +kernel) c428tll_closed c428tlr_closed
theorem c428trl_closed : every (GhostNGram.checkLocal c428M c428S 1) c428trl.values = true := by
  decide +kernel
theorem c428trr_closed : every (GhostNGram.checkLocal c428M c428S 1) c428trr.values = true := by
  decide +kernel
theorem c428tr_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c428trl c428trr (by decide +kernel) c428trl_closed c428trr_closed
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c428tl c428tr (by decide +kernel) c428tl_closed c428tr_closed
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 17701440777
noncomputable def c429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0ccc3f0ff8ffefff80c1f0c8cfc00c003cf3f00f2
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c429t⟩
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  decide +kernel
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 17717440777
noncomputable def c430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f043fc3ff3ffc03f0cfc00c03f000f3cfc
noncomputable def c430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3fffffef0ccc3ff3f83fe03c83f2f0f8ffe
noncomputable def c430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c430tl c430tr
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c430t⟩
theorem c430tl_closed : every (GhostNGram.checkLocal c430M c430S 1) c430tl.values = true := by
  decide +kernel
theorem c430tr_closed : every (GhostNGram.checkLocal c430M c430S 1) c430tr.values = true := by
  decide +kernel
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c430tl c430tr (by decide +kernel) c430tl_closed c430tr_closed
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 17727040777
noncomputable def c431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2f0fbc3203043c103c8cfcf3f003c00c03f003f03fc
noncomputable def c431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffc330fccffef3f83fefff8c3f
noncomputable def c431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c431tl c431tr
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c431t⟩
theorem c431tl_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tl.values = true := by
  decide +kernel
theorem c431tr_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tr.values = true := by
  decide +kernel
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c431tl c431tr (by decide +kernel) c431tl_closed c431tr_closed
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 17730296777
noncomputable def c432tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff34f0323f3343f0d3c334f3cd03034000100304003c000c00c30030f0330d
noncomputable def c432tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f0f0fff3f3fc3cffcf3fffcffc33fcccc00f23ccc8ff32fc0cfff33
noncomputable def c432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c432tl c432tr
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c432t⟩
theorem c432tl_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tl.values = true := by
  decide +kernel
theorem c432tr_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tr.values = true := by
  decide +kernel
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 2) c432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c432tl c432tr (by decide +kernel) c432tl_closed c432tr_closed
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 17730312777
noncomputable def c433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f30ffcf2f0cfc3f03cbccdf0c80c100c003c3334cf2
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c433t⟩
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  decide +kernel
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 17813440777
noncomputable def c434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ef3cbff2fcc80c1f0c80f23cf3c3c0cf003c00c033030f3f3c
noncomputable def c434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcfff0ffff330fcf3ffccffcef0cfcce0338cce3f3bcf3
noncomputable def c434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c434tl c434tr
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c434t⟩
theorem c434tl_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tl.values = true := by
  decide +kernel
theorem c434tr_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tr.values = true := by
  decide +kernel
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c434tl c434tr (by decide +kernel) c434tl_closed c434tr_closed
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 17845440777
noncomputable def c435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf07c323ff3ffc0304cfcf3f003c00c03f003f03fc
noncomputable def c435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3fffffef0ccc3ff3f83fe0fcbc3e33f8ffe
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c435t⟩
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tl.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tr.values = true := by
  decide +kernel
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 17877440777
noncomputable def c436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cbc0efcc80c1f0c80f23cf3c3c0cf003c00c033030f3f3c
noncomputable def c436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fcf3ffcffcff30fff33f3cfcce0338ccef0cfc3f
noncomputable def c436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c436tl c436tr
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c436t⟩
theorem c436tl_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tl.values = true := by
  decide +kernel
theorem c436tr_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tr.values = true := by
  decide +kernel
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c436tl c436tr (by decide +kernel) c436tl_closed c436tr_closed
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 17909440777
noncomputable def c437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf07c323ff3ffc0304cfcf3f003c00c03f003f03fc
noncomputable def c437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cff3fffc3330fccff0ff8ffe0fcbc3ef3fbffe
noncomputable def c437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c437tl c437tr
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c437t⟩
theorem c437tl_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tl.values = true := by
  decide +kernel
theorem c437tr_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tr.values = true := by
  decide +kernel
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c437tl c437tr (by decide +kernel) c437tl_closed c437tr_closed
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 18325440777
noncomputable def c438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ffc0c0cef00fcc3030433c3cf003c00c033030f00f2
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c438t⟩
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  decide +kernel
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 18335040777
noncomputable def c439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ffc0fc030c0fcc303c8f3c0304c3c00c003c0cf00ce
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c439t⟩
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  decide +kernel
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 18357440777
noncomputable def c440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf20fc80c13ff3ffc0f07c3c03f003c00c03f030f03fc
noncomputable def c440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3ffffef00c3fe33fbcfe3ff8c3f
noncomputable def c440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c440tl c440tr
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c440t⟩
theorem c440tl_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tl.values = true := by
  decide +kernel
theorem c440tr_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tr.values = true := by
  decide +kernel
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c440tl c440tr (by decide +kernel) c440tl_closed c440tr_closed
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 18367040777
noncomputable def c441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfffc330ffcc3f00ff030f0c0f23cf00c130f00300cc003c0cf00fe
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c441t⟩
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  decide +kernel
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 18370288777
noncomputable def c442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03cbc03030403000f0c0d
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c442t⟩
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  decide +kernel
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 18453440777
noncomputable def c443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f303bc03030403000f00f2
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c443t⟩
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  decide +kernel
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 18485440777
noncomputable def c444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf040f23ff3ffc0304cfcf3f003c00c03f003f03fc
noncomputable def c444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3ffffef00c3fe30fbc3e3ff8c3f
noncomputable def c444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c444tl c444tr
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c444t⟩
theorem c444tl_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tl.values = true := by
  decide +kernel
theorem c444tr_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tr.values = true := by
  decide +kernel
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c444tl c444tr (by decide +kernel) c444tl_closed c444tr_closed
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 18626296777
noncomputable def c445tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x400c1000f3f3f0fffc00c3cfc3c3f330ffcc00c30000c3f030ff0c3fcf0
noncomputable def c445tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f0f0fcf3333c0ccfc333fcccf3cd3ff34f0cd0cc343f0d3f33400f2
noncomputable def c445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c445tl c445tr
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c445t⟩
theorem c445tl_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tl.values = true := by
  decide +kernel
theorem c445tr_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tr.values = true := by
  decide +kernel
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 2) c445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c445tl c445tr (by decide +kernel) c445tl_closed c445tr_closed
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 18626376777
noncomputable def c446tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff43c133f7cfd03f03fc00c3c3000f00c1
noncomputable def c446tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0ccc3ffff40f20fcbc3f
noncomputable def c446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c446tl c446tr
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c446t⟩
theorem c446tl_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tl.values = true := by
  decide +kernel
theorem c446tr_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tr.values = true := by
  decide +kernel
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c446tl c446tr (by decide +kernel) c446tl_closed c446tr_closed
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 18626392777
noncomputable def c447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fcc3ff0ffcff03c8cfdf3f403c00c3c300307c33
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c447t⟩
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  decide +kernel
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 18965440777
noncomputable def c448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3fffccc3ffccc3cef0cfcf30304cfc3ff003c00c03300cf00f2
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c448t⟩
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  decide +kernel
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 18975040777
noncomputable def c449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f383f20f383c1fff00c103c83fc33f3cfc0cf003003c003c03f0ffc
noncomputable def c449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3f0cfcf3f33fcc3f3fcfff333cfc330ccff33f3cfc3f
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c449t⟩
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tl.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tr.values = true := by
  decide +kernel
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 18997440777
noncomputable def c450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f043fc3ff3ffc03f0cfc00c03f000f3cfc
noncomputable def c450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcfffffbc330fc83fe3ff8c3f
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c450t⟩
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tl.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tr.values = true := by
  decide +kernel
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 19007040777
noncomputable def c451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf20fc83fc03043c103f0cfc00c03f000f3cfc
noncomputable def c451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0fccc3f3ffbffef0cfc3f
noncomputable def c451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c451tl c451tr
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c451t⟩
theorem c451tl_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tl.values = true := by
  decide +kernel
theorem c451tr_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tr.values = true := by
  decide +kernel
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c451tl c451tr (by decide +kernel) c451tl_closed c451tr_closed
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 19010288777
noncomputable def c452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cffcf3f0cff33ffccccd3f3433c00c003c03040f2
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c452t⟩
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  decide +kernel
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 19093440777
noncomputable def c453t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cffcf3f0cff33ffcc0f2333833c00c003c0304fce
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c453t⟩
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  decide +kernel
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 19125440777
noncomputable def c454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf20fcbffc03043c103f03fc00c03f000f0ffc
noncomputable def c454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcfffffbc33f3f83fe3ff8c3f
noncomputable def c454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c454tl c454tr
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c454t⟩
theorem c454tl_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tl.values = true := by
  decide +kernel
theorem c454tr_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tr.values = true := by
  decide +kernel
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c454tl c454tr (by decide +kernel) c454tl_closed c454tr_closed
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 21890304777
noncomputable def c455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c80cdc334c3203070c100c003cc00700d
noncomputable def c455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff00ccc3f30c0f2ccc8f32fccb0f2
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c455t⟩
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tl.values = true := by
  decide +kernel
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tr.values = true := by
  decide +kernel
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 21954312777
noncomputable def c456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03c8303030403000f00cd
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c456t⟩
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  decide +kernel
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 22594312777
noncomputable def c457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0fc33330fc33f03c80cd333433c00c003c0304cf2
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c457t⟩
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  decide +kernel
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 24549440777
noncomputable def c458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03f83c330fc0c100c003c30f00f2
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c458t⟩
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  decide +kernel
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 25189440777
noncomputable def c459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33f83f330fc0c100c003cf0f00f2
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c459t⟩
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  decide +kernel
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 143864777
noncomputable def c460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303c800e000c0c100c003c00040cd
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c460t⟩
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  decide +kernel
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 175864777
noncomputable def c461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc3300f0f200f83c3c3370c1033700100c003c03040f2
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c461t⟩
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  decide +kernel
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 3971072777
noncomputable def c462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c00f03c8003030c00d033400100c003c0304032
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c462t⟩
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 1) c462t.values = true := by
  decide +kernel
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 14211072777
noncomputable def c463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f20f0c0c100c0c3000f00cd
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c463t⟩
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  decide +kernel
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 7811136777
noncomputable def c464tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0c13cf04f001f0ff3cffc003040f3cf03f0003c000c3c030f00f3ccfc
noncomputable def c464tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c3fcf3cfc8fff200f0c00f23c3c800fd0c0f43f3d033f40cf2
noncomputable def c464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65473) c464tl c464tr
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c464t⟩
theorem c464tl_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tl.values = true := by
  decide +kernel
theorem c464tr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tr.values = true := by
  decide +kernel
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 2) c464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65473) c464tl c464tr (by decide +kernel) c464tl_closed c464tr_closed
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 137544777
noncomputable def c465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0cc0e03cb0f20f0f0c103f700100c003c03070fd
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c465t⟩
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  decide +kernel
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 143944777
noncomputable def c466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc3c00f0f230383c3c3f70c103f400100c003c03040f2
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c466t⟩
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  decide +kernel
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 150344777
noncomputable def c467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c303c8c0e030403000f00fd
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c467t⟩
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  decide +kernel
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 166344777
noncomputable def c468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e0f0fcfd03c8c3e03040fd00c3c3000f0cfd
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c468t⟩
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  decide +kernel
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 175944777
noncomputable def c469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc3cf0cfc3f00f0f230f83c3c3f70c103f700100c003c03040f2
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c469t⟩
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  decide +kernel
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 182344777
noncomputable def c470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0f0cc3e03c83f233f80c103f40fc00c003c0ff03fd
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c470t⟩
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  decide +kernel
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 185544777
noncomputable def c471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c303c8c3e030403000f00fd
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c471t⟩
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  decide +kernel
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 188744777
noncomputable def c472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0f0ccfe30f80fe0ff83fd03c80c100c003c03f43f2
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c472t⟩
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  decide +kernel
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 3971152777
noncomputable def c473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f703d03f40c100c003cc0070c1
noncomputable def c473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f3c33f0ccc303cb0f2300c3c3
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c473t⟩
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tl.values = true := by
  decide +kernel
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tr.values = true := by
  decide +kernel
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 7811152777
noncomputable def c474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f03c83c3030403000f00fd
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c474t⟩
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  decide +kernel
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 14211152777
noncomputable def c475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffcfd03c83c303040fd00c3c3000f0cfd
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c475t⟩
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  decide +kernel
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 20611152777
noncomputable def c476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3c303c83f230fc0c103f40fc00c003c0ff03fd
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c476t⟩
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  decide +kernel
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 201472777
noncomputable def c477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c3c300380ce000c00d00c800100c003c03040f2
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c477t⟩
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  decide +kernel
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 201552777
noncomputable def c478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c803dc0c80c100c003c00070c1
noncomputable def c478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0cc03c0380cec338cc3
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c478t⟩
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tl.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tr.values = true := by
  decide +kernel
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 2767840777
noncomputable def c479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0ce0f0c0c100c003c00040f2
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c479t⟩
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  decide +kernel
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 230240777
noncomputable def c480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c303c80fe30f003000f00c1
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c480t⟩
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  decide +kernel
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 233456777
noncomputable def c481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0f0fec3c80fe0f0f0c1303700100c003c03040f2
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c481t⟩
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  decide +kernel
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 233488777
noncomputable def c482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c303c80fe030403000f0c0d
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c482t⟩
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  decide +kernel
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 233496777
noncomputable def c483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330340f203f80c100c003c000400d
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c483t⟩
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  decide +kernel
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 233528777
noncomputable def c484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f83c303fbcfd03c8cfef0f40c130f403c00c3c30f0f0cfd
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c484t⟩
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  decide +kernel
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 233568777
noncomputable def c485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe0f0c3f23ff40f203f80c130f40fc00c003c0ff0cfd
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c485t⟩
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  decide +kernel
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 233576777
noncomputable def c486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c0fe0ff80f20ff4ffd0fc80fd0f04c3d0ff003000f00fc0304cfd
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c486t⟩
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  decide +kernel
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 233584777
noncomputable def c487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c303c80fe030403000f0c3d
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c487t⟩
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  decide +kernel
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 7916640777
noncomputable def c488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0fbcf2fcc80f2ffcbf3c030433c00c003c3cf3c32
noncomputable def c488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf0f0cccff33c3fe3ff8cfefcf80fef3fbffe
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c488t⟩
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tl.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tr.values = true := by
  decide +kernel
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 20716640777
noncomputable def c489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbc3203c83f23ff3ffc00c003c0ff00c1
noncomputable def c489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffff83c333fc3fe03f8cfef3f8ffe
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c489t⟩
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tl.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tr.values = true := by
  decide +kernel
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 2799840777
noncomputable def c490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc3303c3c303fb0fecf0f0c103cb00100c003c03070f2
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c490t⟩
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  decide +kernel
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 7919840777
noncomputable def c491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f03f83c3030403000f00f2
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c491t⟩
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  decide +kernel
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 20719840777
noncomputable def c492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3c303f83fe30fc0c103c80fc00c003c0ff03f2
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c492t⟩
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  decide +kernel
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 2819064777
noncomputable def c493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c0f2030c3c3030400d00c003c0004032
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c493t⟩
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  decide +kernel
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 2819144777
noncomputable def c494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0f20f0c03d00c003c0304c32
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c494t⟩
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  decide +kernel
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 4105440777
noncomputable def c495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c00e0f0c0c100c003c00040f2
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c495t⟩
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  decide +kernel
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 14342240777
noncomputable def c496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0ce0f0c0c100c003c30f00f2
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c496t⟩
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  decide +kernel
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 14358240777
noncomputable def c497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c303fc0c103c80ce30f033c00c033000f0f3c
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c497t⟩
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  decide +kernel
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 14361440777
noncomputable def c498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc03f0cfc0ff003c00c00f00fc0c3c
noncomputable def c498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0f383c303fc3f203043c103c80ce
noncomputable def c498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c498tl c498tr
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c498t⟩
theorem c498tl_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tl.values = true := by
  decide +kernel
theorem c498tr_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tr.values = true := by
  decide +kernel
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c498tl c498tr (by decide +kernel) c498tl_closed c498tr_closed
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 14374240777
noncomputable def c499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0fe0f0c0c100c003c30f00f2
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c499t⟩
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  decide +kernel
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 14380640777
noncomputable def c500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33ffcfe03f8cfe0f0cc3ef0c80f2f0f003000f0c3c0307c3e
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c500t⟩
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  decide +kernel
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 14390240777
noncomputable def c501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff0cfc0ff0c3c00c03f000f00fc
noncomputable def c501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c303fc0fe0f040f20fc83fe
noncomputable def c501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c501tl c501tr
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c501t⟩
theorem c501tl_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tl.values = true := by
  decide +kernel
theorem c501tr_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tr.values = true := by
  decide +kernel
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c501tl c501tr (by decide +kernel) c501tl_closed c501tr_closed
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 14393440777
noncomputable def c502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3c303fc0fe03c83f20ff80c10ff0ffc03f003000f0c3c33f03c1
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c502t⟩
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  decide +kernel
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 14396640777
noncomputable def c503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc3fe0fc80fe0f0cffc0304c3c00c003c33f00f2
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c503t⟩
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  decide +kernel
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 14399840777
noncomputable def c504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0fe0f0c0c100c003c30f00f2
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c504t⟩
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  decide +kernel
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 15619088777
noncomputable def c505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff03c83c3030403000f0c0d
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c505t⟩
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  decide +kernel
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 15619144777
noncomputable def c506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc0f20f0c0ff30f7c3d00c003c0307c32
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c506t⟩
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  decide +kernel
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 15619168777
noncomputable def c507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc3f23ff40f20f0c0c130f40fc00c003c0ff0cfd
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c507t⟩
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  decide +kernel
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 16905440777
noncomputable def c508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ff3c330383c33f0f0c103cb00100c003c03070f2
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c508t⟩
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  decide +kernel
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part096

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part096
noncomputable def c509M : Machine 4 := unpackMachine4 713544777
noncomputable def c509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f7cfc00c003c33f3001
noncomputable def c509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcf3cec3c8c0e0f38fce
noncomputable def c509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c509tl c509tr
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c509t⟩
theorem c509tl_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tl.values = true := by
  decide +kernel
theorem c509tr_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tr.values = true := by
  decide +kernel
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c509tl c509tr (by decide +kernel) c509tl_closed c509tr_closed
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 745456777
noncomputable def c510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3370c1c034ccdf3f000100c003c33f00c1
noncomputable def c510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fccffec3c83fecffbffe
noncomputable def c510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c510tl c510tr
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c510t⟩
theorem c510tl_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tl.values = true := by
  decide +kernel
theorem c510tr_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tr.values = true := by
  decide +kernel
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c510tl c510tr (by decide +kernel) c510tl_closed c510tr_closed
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 8428640777
noncomputable def c511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc8c3e03cbc32fccbcf23ff3f3c33f033c00c003c3cf00c1
noncomputable def c511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccffff83f3f33fcfe0ff80fe3cfbf3e33f8ffe
noncomputable def c511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c511tl c511tr
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c511t⟩
theorem c511tl_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tl.values = true := by
  decide +kernel
theorem c511tr_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tr.values = true := by
  decide +kernel
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c511tl c511tr (by decide +kernel) c511tl_closed c511tr_closed
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 21228640777
noncomputable def c512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2fff00c1f0c83fc00c003c33f0ffc
noncomputable def c512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffff83f333fc3fef0f8cfef3f8ffe
noncomputable def c512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c512tl c512tr
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c512t⟩
theorem c512tl_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tl.values = true := by
  decide +kernel
theorem c512tr_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tr.values = true := by
  decide +kernel
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c512tl c512tr (by decide +kernel) c512tl_closed c512tr_closed
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 8451048777
noncomputable def c513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cff20fcc0f23334fcd33cb3fcccf30fcc0f00300cc003c0cf00c1
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c513t⟩
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  decide +kernel
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 11011048777
noncomputable def c514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff00c10cf333cc3f33f000f333000c3030c3c303c
noncomputable def c514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3cf33c8ff203ccfcd0cc8f0d3f04c0d33340f2
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c514t⟩
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tl.values = true := by
  decide +kernel
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tr.values = true := by
  decide +kernel
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 21251048777
noncomputable def c515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1c3f03fccff303c00c03f000f00fc
noncomputable def c515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff20fcccf23334fcd03c83f2
noncomputable def c515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c515tl c515tr
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c515t⟩
theorem c515tl_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tl.values = true := by
  decide +kernel
theorem c515tr_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tr.values = true := by
  decide +kernel
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c515tl c515tr (by decide +kernel) c515tl_closed c515tr_closed
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 23811048777
noncomputable def c516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3ff0fc80f233c8ff233373fc030703c00c003cc3f0fcd
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c516t⟩
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  decide +kernel
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 771056777
noncomputable def c517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fcc0f2c3cb3f333370c1c03400100c003c0307ccd
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c517t⟩
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  decide +kernel
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 774264777
noncomputable def c518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f3c3cb00ecfccccdf3340c100c003cc3040f2
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c518t⟩
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  decide +kernel
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 777464777
noncomputable def c519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fcf0f2c03b3f3f3370c1333400100c003c03040f2
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c519t⟩
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  decide +kernel
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 790264777
noncomputable def c520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0f2003b00e03040cd00c0c3000f0ccd
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c520t⟩
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  decide +kernel
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 822264777
noncomputable def c521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33343fc03043c13fc003c00c0cf00fc00fc
noncomputable def c521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c3f83fecffb03e3f340f20fc80fe
noncomputable def c521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c521tl c521tr
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c521t⟩
theorem c521tl_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tl.values = true := by
  decide +kernel
theorem c521tr_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tr.values = true := by
  decide +kernel
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c521tl c521tr (by decide +kernel) c521tl_closed c521tr_closed
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 8451072777
noncomputable def c522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c0f20fcc00f03040cd00c0c3000f0ccd
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c522t⟩
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  decide +kernel
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 11011072777
noncomputable def c523tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0ccf030fc0cff030cc0cf30000c0c030330c0c0f0
noncomputable def c523tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf004c3fc33ff3300133cf0c0fc030f0cc3c30cf0ccfc
noncomputable def c523tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49212) c523tlll c523tllr
noncomputable def c523tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff0433c1ccf043fc1cc3043cc1cfc0400c10c3073cc1
noncomputable def c523tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ccd0c33730cd0f3343f0dcf034330dccc373f0d
noncomputable def c523tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c523tlrl c523tlrr
noncomputable def c523tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209665) c523tll c523tlr
noncomputable def c523trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc83332cccc80f320f0cb3c32cff343032cc0c80332
noncomputable def c523trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300cf33f20ffcb3ff20f3cb3cf2003c830f2cc3c833f2
noncomputable def c523trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c523trll c523trlr
noncomputable def c523trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3303cc3f333fccc00f033ccccf330ccccf33303cc03f3
noncomputable def c523trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcf00f3cc3cf03f3c0ccf33c3c00cf3033ccccf
noncomputable def c523trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49935) c523trrl c523trrr
noncomputable def c523tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52275) c523trl c523trr
noncomputable def c523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209869) c523tl c523tr
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c523t⟩
theorem c523tlll_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tlll.values = true := by
  decide +kernel
theorem c523tllr_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tllr.values = true := by
  decide +kernel
theorem c523tll_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49212) c523tlll c523tllr (by decide +kernel) c523tlll_closed c523tllr_closed
theorem c523tlrl_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tlrl.values = true := by
  decide +kernel
theorem c523tlrr_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tlrr.values = true := by
  decide +kernel
theorem c523tlr_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c523tlrl c523tlrr (by decide +kernel) c523tlrl_closed c523tlrr_closed
theorem c523tl_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209665) c523tll c523tlr (by decide +kernel) c523tll_closed c523tlr_closed
theorem c523trll_closed : every (GhostNGram.checkLocal c523M c523S 2) c523trll.values = true := by
  decide +kernel
theorem c523trlr_closed : every (GhostNGram.checkLocal c523M c523S 2) c523trlr.values = true := by
  decide +kernel
theorem c523trl_closed : every (GhostNGram.checkLocal c523M c523S 2) c523trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c523trll c523trlr (by decide +kernel) c523trll_closed c523trlr_closed
theorem c523trrl_closed : every (GhostNGram.checkLocal c523M c523S 2) c523trrl.values = true := by
  decide +kernel
theorem c523trrr_closed : every (GhostNGram.checkLocal c523M c523S 2) c523trrr.values = true := by
  decide +kernel
theorem c523trr_closed : every (GhostNGram.checkLocal c523M c523S 2) c523trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49935) c523trrl c523trrr (by decide +kernel) c523trrl_closed c523trrr_closed
theorem c523tr_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52275) c523trl c523trr (by decide +kernel) c523trl_closed c523trr_closed
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 2) c523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209869) c523tl c523tr (by decide +kernel) c523tl_closed c523tr_closed
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 14851072777
noncomputable def c524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340cdc3340c100c0c3000f30c1
noncomputable def c524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffff300ff3f303cb0f20fccff3
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c524t⟩
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tl.values = true := by
  decide +kernel
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tr.values = true := by
  decide +kernel
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 21251072777
noncomputable def c525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33343fc03043c13fc003c00c0cf00fc00fc
noncomputable def c525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc3f33f340f20fcb03f
noncomputable def c525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c525tl c525tr
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c525t⟩
theorem c525tl_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tl.values = true := by
  decide +kernel
theorem c525tr_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tr.values = true := by
  decide +kernel
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c525tl c525tr (by decide +kernel) c525tl_closed c525tr_closed
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 23811072777
noncomputable def c526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ffc0fcff20fcf0ff33c8fcd03c80c100c003c33343f2
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c526t⟩
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  decide +kernel
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 790328777
noncomputable def c527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccfd03c8cce0cf3f3c00c003cf0f00c1
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c527t⟩
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  decide +kernel
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 793528777
noncomputable def c528tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffcfff3cfc03f0cfc0ff0ff000f0cf000c00f00fc3c3c
noncomputable def c528tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f383f30fc8cce0f383fd3ff433d03043c133f40f2
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c528t⟩
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tl.values = true := by
  decide +kernel
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tr.values = true := by
  decide +kernel
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 796728777
noncomputable def c529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcfff3c3c0cf3f3cf3c3ff000c3c30fcc003c
noncomputable def c529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcc30e3338fce3ff403230f4f3d33f40f2
noncomputable def c529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c529tl c529tr
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c529t⟩
theorem c529tl_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tl.values = true := by
  decide +kernel
theorem c529tr_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tr.values = true := by
  decide +kernel
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c529tl c529tr (by decide +kernel) c529tl_closed c529tr_closed
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 822328777
noncomputable def c530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83f30fc8ffd03c8cfe03043fcfff3c3c00c003cf3f0cfd
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c530t⟩
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  decide +kernel
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 825528777
noncomputable def c531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3043fc3ff3ffc03f0cfc00c003cf0f3cfc
noncomputable def c531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333f83fe3ff80f233f43fd3ff43f2
noncomputable def c531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c531tl c531tr
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c531t⟩
theorem c531tl_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tl.values = true := by
  decide +kernel
theorem c531tr_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tr.values = true := by
  decide +kernel
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c531tl c531tr (by decide +kernel) c531tl_closed c531tr_closed
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 828728777
noncomputable def c532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83f333f80f20fc83fe33f7ffc0307c3c00c003cf3f0ffd
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c532t⟩
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  decide +kernel
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 777544777
noncomputable def c533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fcf0f2f03b3f3f3f70c133f700100c003c03040f2
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c533t⟩
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  decide +kernel
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 790344777
noncomputable def c534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3383f303cbc0efc3833c030403c00c033030f0cfd
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c534t⟩
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  decide +kernel
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 806344777
noncomputable def c535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f3f40f2f0f80c100c3c3000f0cfd
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c535t⟩
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  decide +kernel
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 822344777
noncomputable def c536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c10ff0ffc03040fc00c03f000f0cfc
noncomputable def c536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fefffbc3e3ff40f20fcbcfe
noncomputable def c536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c536tl c536tr
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c536t⟩
theorem c536tl_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tl.values = true := by
  decide +kernel
theorem c536tr_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tr.values = true := by
  decide +kernel
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c536tl c536tr (by decide +kernel) c536tl_closed c536tr_closed
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 825544777
noncomputable def c537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f303cbc3e030403000f0cfd
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c537t⟩
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  decide +kernel
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 828744777
noncomputable def c538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83f30ff8cfef3f8ffe0fc8ffd03c80c100c003c33f7c3e
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c538t⟩
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  decide +kernel
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 14851152777
noncomputable def c539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff3f40f20fcc0c100c3c3000f0cfd
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c539t⟩
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  decide +kernel
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 8518240777
noncomputable def c540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfce0fccff203c8cf2333b3fcccf30fcc0f00300cc003c0cf00c1
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c540t⟩
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  decide +kernel
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 9798240777
noncomputable def c541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc070fc0ff33fc00f303c00c00f00fc00fc
noncomputable def c541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3338fce0fcc3f20f040f233c8ff2
noncomputable def c541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c541tl c541tr
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c541t⟩
theorem c541tl_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tl.values = true := by
  decide +kernel
theorem c541tr_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tr.values = true := by
  decide +kernel
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c541tl c541tr (by decide +kernel) c541tl_closed c541tr_closed
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 21318240777
noncomputable def c542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1c3f03fccff303c00c03f000f00fc
noncomputable def c542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfce0fccff203c8cf20fc8cce
noncomputable def c542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c542tl c542tr
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c542t⟩
theorem c542tl_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tl.values = true := by
  decide +kernel
theorem c542tr_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tr.values = true := by
  decide +kernel
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c542tl c542tr (by decide +kernel) c542tl_closed c542tr_closed
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 22598240777
noncomputable def c543tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3043fccff00fc00c003cc0f30fc
noncomputable def c543tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfce0fccff203c8cf20fc8cce
noncomputable def c543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c543tl c543tr
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c543t⟩
theorem c543tl_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tl.values = true := by
  decide +kernel
theorem c543tr_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tr.values = true := by
  decide +kernel
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c543tl c543tr (by decide +kernel) c543tl_closed c543tr_closed
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 841448777
noncomputable def c544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f3333bccecfcf00d03c80c100c003cc3070f2
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c544t⟩
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  decide +kernel
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 841456777
noncomputable def c545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fccccef33b3f303cb0c1c03400100c003c03070f2
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c545t⟩
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  decide +kernel
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 841464777
noncomputable def c546tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f2c03403203c80c100c003cc0070c1
noncomputable def c546tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf0f3333bcce03cc3f3
noncomputable def c546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c546tl c546tr
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c546t⟩
theorem c546tl_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tl.values = true := by
  decide +kernel
theorem c546tr_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tr.values = true := by
  decide +kernel
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c546tl c546tr (by decide +kernel) c546tl_closed c546tr_closed
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 841488777
noncomputable def c547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33383f3cc340cd03c833c030433000c0c3000f300d
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c547t⟩
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  decide +kernel
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 841528777
noncomputable def c548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f403dc0f40fd30f00c100c0c3000f30c1
noncomputable def c548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fccccec3c80cec33bcce
noncomputable def c548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c548tl c548tr
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c548t⟩
theorem c548tl_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tl.values = true := by
  decide +kernel
theorem c548tr_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tr.values = true := by
  decide +kernel
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c548tl c548tr (by decide +kernel) c548tl_closed c548tr_closed
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 841568777
noncomputable def c549tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c103f03fc0304ff000c0cf00fc003c
noncomputable def c549tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccce3f380f2c3f43fdcff43f2
noncomputable def c549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c549tl c549tr
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c549t⟩
theorem c549tl_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tl.values = true := by
  decide +kernel
theorem c549tr_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tr.values = true := by
  decide +kernel
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c549tl c549tr (by decide +kernel) c549tl_closed c549tr_closed
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 841592777
noncomputable def c550tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cb03d03c80c100c003cc0070c1
noncomputable def c550tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcf3333bcce33cc3f3
noncomputable def c550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c550tl c550tr
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c550t⟩
theorem c550tl_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tl.values = true := by
  decide +kernel
theorem c550tr_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tr.values = true := by
  decide +kernel
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c550tl c550tr (by decide +kernel) c550tl_closed c550tr_closed
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 3407840777
noncomputable def c551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcf00fcfcfcce0fccff3c3cb0c103c800100c003c0304cce
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c551t⟩
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  decide +kernel
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 9807840777
noncomputable def c552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0130043010ff00fcc3f33fc00f03f0cfc00f000c3030c3c303c
noncomputable def c552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cfc03cfce0fcf0cf3fc8cf20fc8fc133043c103c8cce
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c552t⟩
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tl.values = true := by
  decide +kernel
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tr.values = true := by
  decide +kernel
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 22607840777
noncomputable def c553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c13f073fc0304cc103f30fc00c003cc0f03fc
noncomputable def c553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fc3fc3ff3338fce33c83f23fc83f3
noncomputable def c553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c553tl c553tr
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c553t⟩
theorem c553tl_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tl.values = true := by
  decide +kernel
theorem c553tr_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tr.values = true := by
  decide +kernel
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c553tl c553tr (by decide +kernel) c553tl_closed c553tr_closed
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 870240777
noncomputable def c554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f303c8cfef0f003000f00c1
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c554t⟩
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  decide +kernel
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 873456777
noncomputable def c555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fcccfef3fb3f303cb0c1f03700100c003c03070f2
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c555t⟩
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 1) c555t.values = true := by
  decide +kernel
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 873488777
noncomputable def c556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0f203f8cfe0304c0d00c003c30f3c0d
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c556t⟩
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  decide +kernel
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 873496777
noncomputable def c557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc0d03c8cfe030400d00c003c0004c0d
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c557t⟩
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  decide +kernel
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 873528777
noncomputable def c558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f83f3f3f40f233f80c1f0f403c00c3c30f0f0cfd
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c558t⟩
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  decide +kernel
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 873568777
noncomputable def c559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40c1f0f43fc00c003c33f0ffc
noncomputable def c559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe3ff83f23ff7ffd03c8cfe
noncomputable def c559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c559tl c559tr
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c559t⟩
theorem c559tl_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tl.values = true := by
  decide +kernel
theorem c559tr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tr.values = true := by
  decide +kernel
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c559tl c559tr (by decide +kernel) c559tl_closed c559tr_closed
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 873576777
noncomputable def c560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43c1f0f43fc00c003c03f00c1
noncomputable def c560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccfe3ff80f20ff4ffdfff43f2
noncomputable def c560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c560tl c560tr
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c560t⟩
theorem c560tl_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tl.values = true := by
  decide +kernel
theorem c560tr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tr.values = true := by
  decide +kernel
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c560tl c560tr (by decide +kernel) c560tl_closed c560tr_closed
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 873584777
noncomputable def c561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f303c8cfe030403000f3c3d
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c561t⟩
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  decide +kernel
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 8556640777
noncomputable def c562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc8c3efcc80f2f3cbf3c030433c00c003c3cf3c32
noncomputable def c562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf0fccccff33fcfe3ff80fe3cfbf3e33fbffe
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c562t⟩
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tl.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tr.values = true := by
  decide +kernel
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 21356640777
noncomputable def c563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20307c3203c8ffc00c003c0ff3ffc
noncomputable def c563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc3f333fcffe33fbcfe0ffbffe
noncomputable def c563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c563tl c563tr
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c563t⟩
theorem c563tl_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tl.values = true := by
  decide +kernel
theorem c563tr_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tr.values = true := by
  decide +kernel
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c563tl c563tr (by decide +kernel) c563tl_closed c563tr_closed
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 3439840777
noncomputable def c564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfc0fcfcfcfe0fccff3c3cb0c103cb00100c003c0304cfe
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c564t⟩
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  decide +kernel
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 8559840777
noncomputable def c565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccfe0fccc0f03040f200c003c30f00fe
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c565t⟩
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 1) c565t.values = true := by
  decide +kernel
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 21359840777
noncomputable def c566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80c103c83fc00c003c33f0ffc
noncomputable def c566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0ff8ffe0fcccff
noncomputable def c566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c566tl c566tr
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c566t⟩
theorem c566tl_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tl.values = true := by
  decide +kernel
theorem c566tr_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tr.values = true := by
  decide +kernel
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c566tl c566tr (by decide +kernel) c566tl_closed c566tr_closed
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 3459064777
noncomputable def c567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f2c03403203c80c100c003cc0070c1
noncomputable def c567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc0f333cff3c3cc3f3cfcfff3
noncomputable def c567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c567tl c567tr
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c567t⟩
theorem c567tl_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tl.values = true := by
  decide +kernel
theorem c567tr_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tr.values = true := by
  decide +kernel
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c567tl c567tr (by decide +kernel) c567tl_closed c567tr_closed
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 3459088777
noncomputable def c568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccccfcc340cd03c833c030433000c0c3000f300d
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c568t⟩
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  decide +kernel
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 3459144777
noncomputable def c569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cb03d30cb0c100c003c030403d
noncomputable def c569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0cf333fff30fcf3f33fcc0cf
noncomputable def c569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c569tl c569tr
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c569t⟩
theorem c569tl_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tl.values = true := by
  decide +kernel
theorem c569tr_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tr.values = true := by
  decide +kernel
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c569tl c569tr (by decide +kernel) c569tl_closed c569tr_closed
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 3459168777
noncomputable def c570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c103f03fc0304ff000c0cf00fc003c
noncomputable def c570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3f3333c0f2c3f43fdcff43f2
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c570t⟩
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tl.values = true := by
  decide +kernel
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tr.values = true := by
  decide +kernel
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 4745440777
noncomputable def c571t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf3fcc3f3cfcfff3c3cb0c103c800100c003c030700e
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c571t⟩
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  decide +kernel
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 14982240777
noncomputable def c572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff3ffcf3f03fccff00fcc3f303c00c003cf0f0cfc
noncomputable def c572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffcfce0fcccff3fc8cce03c8cf20fc83ce
noncomputable def c572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c572tl c572tr
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c572t⟩
theorem c572tl_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tl.values = true := by
  decide +kernel
theorem c572tr_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tr.values = true := by
  decide +kernel
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 1) c572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c572tl c572tr (by decide +kernel) c572tl_closed c572tr_closed
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 14998240777
noncomputable def c573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc0f233383f30cf3f3c00c003cf0f00c1
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c573t⟩
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  decide +kernel
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 15014240777
noncomputable def c574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fccfe0fcc0c100c003cf0f00f2
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c574t⟩
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  decide +kernel
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 15020640777
noncomputable def c575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff33fbcfe0fcfc3203cbc3c00c003c0307c3e
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c575t⟩
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  decide +kernel
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 15030240777
noncomputable def c576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3ff83f233f83f303043fcfff3c3c00c003cf3f00f2
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c576t⟩
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  decide +kernel
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 15036640777
noncomputable def c577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3ff8cfe0ff83f303cbffc0307c3c00c003cf3f03f2
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c577t⟩
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  decide +kernel
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 15039840777
noncomputable def c578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcffe33f83fe0fcc0c13ff3ffc33f003000f3c3cf3f00f2
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c578t⟩
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 1) c578t.values = true := by
  decide +kernel
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 16259144777
noncomputable def c579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03c83f333ffc3d00c003c0307c32
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c579t⟩
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  decide +kernel
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 17545440777
noncomputable def c580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff3fcc3f3cfcfff3c3cb0c103cb00100c003c0307c0e
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c580t⟩
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  decide +kernel
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 17558240777
noncomputable def c581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcccfff03bf0e033833c030403c00c033030f00f2
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c581t⟩
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  decide +kernel
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 17590240777
noncomputable def c582tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c10ff0ffc03040fc00c03f000f0cfc
noncomputable def c582tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3f333fc3fe0fcbc3ef3fbffe
noncomputable def c582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c582tl c582tr
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c582t⟩
theorem c582tl_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tl.values = true := by
  decide +kernel
theorem c582tr_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tr.values = true := by
  decide +kernel
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c582tl c582tr (by decide +kernel) c582tl_closed c582tr_closed
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part096
