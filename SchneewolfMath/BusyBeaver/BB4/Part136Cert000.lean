import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part136
noncomputable def c0M : Machine 4 := unpackMachine4 11531217
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3833203c8cc100c30300304c0d
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 75555217
noncomputable def c1t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3003cc38f0ec3c8f3203c830e0ccbcc130370c100c00c13307332
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1t⟩
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  decide +kernel
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 139555217
noncomputable def c2tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cbcc1303403203070c100c00013004cc1
noncomputable def c2tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c30ecc38f0ec3c800eccc8f3203cb00e
noncomputable def c2t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2tl c2tr
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2t⟩
theorem c2tl_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tl.values = true := by
  decide +kernel
theorem c2tr_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tr.values = true := by
  decide +kernel
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2tl c2tr (by decide +kernel) c2tl_closed c2tr_closed
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 203555217
noncomputable def c3tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332f304c0d00cb0c100c0c010304cc1
noncomputable def c3tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30030c3b30e3c3800e3cc80f2c3cb00e
noncomputable def c3t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3tl c3tr
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3t⟩
theorem c3tl_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tl.values = true := by
  decide +kernel
theorem c3tr_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tr.values = true := by
  decide +kernel
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3tl c3tr (by decide +kernel) c3tl_closed c3tr_closed
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 267555217
noncomputable def c4t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00cf0e000c30e03cb0f2cc3b3323034332330403003070c1f304f32
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4t⟩
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  decide +kernel
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 1675555217
noncomputable def c5t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003003c33203c830e3304c0d00c0c3003040cd
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5t⟩
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  decide +kernel
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 11915555217
noncomputable def c6t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00c00f03c830e000cc0d03340c100c0c303304332
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c6t⟩
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  decide +kernel
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 14475555217
noncomputable def c7t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300300fc33203c830e3304c0d00c0c3003040cd
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c7t⟩
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  decide +kernel
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 24715555217
noncomputable def c8tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd3304c0d3c34f3000c0c300cc00c1
noncomputable def c8tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff0c300ff30303c830ec00c0c3
noncomputable def c8t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c8tl c8tr
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c8t⟩
theorem c8tl_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tl.values = true := by
  decide +kernel
theorem c8tr_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tr.values = true := by
  decide +kernel
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c8tl c8tr (by decide +kernel) c8tl_closed c8tr_closed
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 459555217
noncomputable def c9t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ec00c33203c800e3304c0d00c0c010304032
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c9t⟩
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  decide +kernel
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 523555217
noncomputable def c10tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230cbcc1303403203070c100c0c01f004cc1
noncomputable def c10tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ec00cc0e0c3b30ec3c800eccc8f3203cb00e
noncomputable def c10t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c10tl c10tr
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c10t⟩
theorem c10tl_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tl.values = true := by
  decide +kernel
theorem c10tr_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tr.values = true := by
  decide +kernel
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c10tl c10tr (by decide +kernel) c10tl_closed c10tr_closed
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 1867555217
noncomputable def c11t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c30ec00cc03303433200c00c133040f2
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c11t⟩
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  decide +kernel
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 8267555217
noncomputable def c12t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c30ec00cc03303433200c00c133040f2
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c12t⟩
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  decide +kernel
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 14667555217
noncomputable def c13t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c03f03c830ec00cc0d03340c100c0c303304332
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c13t⟩
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  decide +kernel
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 21067555217
noncomputable def c14tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33343cd0f04fc13034ff00304cf000c00f00fc0cc1
noncomputable def c14tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0fc0ffc3ff003300c3f20cc80f20c3803f
noncomputable def c14t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c14tl c14tr
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c14t⟩
theorem c14tl_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tl.values = true := by
  decide +kernel
theorem c14tr_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tr.values = true := by
  decide +kernel
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c14tl c14tr (by decide +kernel) c14tl_closed c14tr_closed
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 1995555217
noncomputable def c15tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdf304c0d03370c100c0c300304cc1
noncomputable def c15tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc38f0ec0cf0f2ccc8f3203c830e
noncomputable def c15t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c15tl c15tr
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c15t⟩
theorem c15tl_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tl.values = true := by
  decide +kernel
theorem c15tr_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tr.values = true := by
  decide +kernel
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c15tl c15tr (by decide +kernel) c15tl_closed c15tr_closed
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 3275555217
noncomputable def c16tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc334032f304c0d03340c1c30400100c0c303004cc1
noncomputable def c16tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cc00f0c3b30e3c3b0f20038f320ccb33203cb00e
noncomputable def c16t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c16tl c16tr
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c16t⟩
theorem c16tl_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tl.values = true := by
  decide +kernel
theorem c16tr_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tr.values = true := by
  decide +kernel
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c16tl c16tr (by decide +kernel) c16tl_closed c16tr_closed
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 4555555217
noncomputable def c17tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd00cbcc130340cd03070c100c0c303004cc1
noncomputable def c17tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033003c30ecc38f0ec3c800eccc8f3203cb00e
noncomputable def c17t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c17tl c17tr
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c17t⟩
theorem c17tl_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tl.values = true := by
  decide +kernel
theorem c17tr_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tr.values = true := by
  decide +kernel
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c17tl c17tr (by decide +kernel) c17tl_closed c17tr_closed
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 5835555217
noncomputable def c18tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc8c0d03370cdc304cc100c0c300307cc1
noncomputable def c18tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c38033c0cc30e3cc80f2c3cb30e
noncomputable def c18t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c18tl c18tr
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c18t⟩
theorem c18tl_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tl.values = true := by
  decide +kernel
theorem c18tr_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tr.values = true := by
  decide +kernel
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c18tl c18tr (by decide +kernel) c18tl_closed c18tr_closed
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 8395555217
noncomputable def c19tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc337cc130340cd03070c100c303030c0cc1
noncomputable def c19tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc38f0ec0cf0f2ccc8f3203c830e
noncomputable def c19t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c19tl c19tr
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c19t⟩
theorem c19tl_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tl.values = true := by
  decide +kernel
theorem c19tr_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tr.values = true := by
  decide +kernel
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c19tl c19tr (by decide +kernel) c19tl_closed c19tr_closed
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 9675555217
noncomputable def c20tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3340323034cc1f3040cd0304c01f00400100c0c30c0070c1
noncomputable def c20tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cc00fcc38c0e0c38f0e00380f2c3cb33230c83323ccb00e
noncomputable def c20t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c20tl c20tr
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c20t⟩
theorem c20tl_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tl.values = true := by
  decide +kernel
theorem c20tr_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tr.values = true := by
  decide +kernel
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c20tl c20tr (by decide +kernel) c20tl_closed c20tr_closed
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 10955555217
noncomputable def c21tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb03230340cdc3370c13304c0100c0c300307cc1
noncomputable def c21tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033003c30ecc38f0ec3c800eccc8f3203cb00e
noncomputable def c21t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c21tl c21tr
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c21t⟩
theorem c21tl_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tl.values = true := by
  decide +kernel
theorem c21tr_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tr.values = true := by
  decide +kernel
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c21tl c21tr (by decide +kernel) c21tl_closed c21tr_closed
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 12235555217
noncomputable def c22tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc8c0d03370cdc304cc100c0c300307cc1
noncomputable def c22tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c38033c0cc30e3cc80f2c3cb30e
noncomputable def c22t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c22tl c22tr
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c22t⟩
theorem c22tl_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tl.values = true := by
  decide +kernel
theorem c22tr_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tr.values = true := by
  decide +kernel
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c22tl c22tr (by decide +kernel) c22tl_closed c22tr_closed
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 14795555217
noncomputable def c23tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdf304c0d03370c100c0c300304cc1
noncomputable def c23tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc38f0ec0cf0f2ccc8f3203c830e
noncomputable def c23t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c23tl c23tr
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c23t⟩
theorem c23tl_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tl.values = true := by
  decide +kernel
theorem c23tr_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tr.values = true := by
  decide +kernel
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c23tl c23tr (by decide +kernel) c23tl_closed c23tr_closed
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 16075555217
noncomputable def c24tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd00cbcc130340cd03070c100c0c303004cc1
noncomputable def c24tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303300fc30ecc38f0ec3c800eccc8f3203cb00e
noncomputable def c24t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c24tl c24tr
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c24t⟩
theorem c24tl_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tl.values = true := by
  decide +kernel
theorem c24tr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tr.values = true := by
  decide +kernel
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c24tl c24tr (by decide +kernel) c24tl_closed c24tr_closed
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 17355555217
noncomputable def c25tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c80cdf304c0dc3340c1c304c0100c0c30f004cc1
noncomputable def c25tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303300ff30e303830e3c3b0f20038f320ccb33203cb00e
noncomputable def c25t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c25tl c25tr
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c25t⟩
theorem c25tl_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tl.values = true := by
  decide +kernel
theorem c25tr_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tr.values = true := by
  decide +kernel
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c25tl c25tr (by decide +kernel) c25tl_closed c25tr_closed
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 18635555217
noncomputable def c26tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd3337cc130340cd03070c100c0c30f0c0cc1
noncomputable def c26tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0fcf0ec0ccc33c3c830eccc8f3203cb30e
noncomputable def c26t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c26tl c26tr
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c26t⟩
theorem c26tl_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tl.values = true := by
  decide +kernel
theorem c26tr_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tr.values = true := by
  decide +kernel
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c26tl c26tr (by decide +kernel) c26tl_closed c26tr_closed
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 21195555217
noncomputable def c27tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3073f03fc00c1c3c0cf000c0c3003c03f0
noncomputable def c27tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd30340cdc334fc1f3043c1cf07fc1
noncomputable def c27tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c27tll c27tlr
noncomputable def c27trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f203cb0f20fcb332cf34fcd0cc8f32
noncomputable def c27trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03fcc38f0ec0cf03f
noncomputable def c27tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c27trl c27trr
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c27t⟩
theorem c27tll_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tll.values = true := by
  decide +kernel
theorem c27tlr_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tlr.values = true := by
  decide +kernel
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c27tll c27tlr (by decide +kernel) c27tll_closed c27tlr_closed
theorem c27trl_closed : every (GhostNGram.checkLocal c27M c27S 1) c27trl.values = true := by
  decide +kernel
theorem c27trr_closed : every (GhostNGram.checkLocal c27M c27S 1) c27trr.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c27trl c27trr (by decide +kernel) c27trl_closed c27trr_closed
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 22475555217
noncomputable def c28tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdf304c0d03370c100c0c300304cc1
noncomputable def c28tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc38f0ec0cf0f2ccc8f3203c830e
noncomputable def c28t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c28tl c28tr
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c28t⟩
theorem c28tl_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tl.values = true := by
  decide +kernel
theorem c28tr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tr.values = true := by
  decide +kernel
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c28tl c28tr (by decide +kernel) c28tl_closed c28tr_closed
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 23755555217
noncomputable def c29tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdf304c0d03370c100c0c300304cc1
noncomputable def c29tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc38f0ec0cf0f2ccc8f3203c830e
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c29t⟩
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tl.values = true := by
  decide +kernel
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tr.values = true := by
  decide +kernel
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 779555217
noncomputable def c30tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332f304c0d00cb0c100c0c010304cc1
noncomputable def c30tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330c3b30e3c3800e3cc80f2c3cb00e
noncomputable def c30t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c30tl c30tr
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c30t⟩
theorem c30tl_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tl.values = true := by
  decide +kernel
theorem c30tr_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tr.values = true := by
  decide +kernel
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c30tl c30tr (by decide +kernel) c30tl_closed c30tr_closed
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 843555217
noncomputable def c31tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230cbcc1303403203070c100c0c01f004cc1
noncomputable def c31tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ec0ccc0e0c3b30ec3c800eccc8f3203cb00e
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c31t⟩
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tl.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tr.values = true := by
  decide +kernel
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 907555217
noncomputable def c32tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf323034332ccc8cc100c00c1c307cc1
noncomputable def c32tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33fc3b03330cf30e03cb0f20c38f0e
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c32t⟩
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tl.values = true := by
  decide +kernel
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tr.values = true := by
  decide +kernel
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 1099555217
noncomputable def c33t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc0f20c38c0d00c00c13304332
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c33t⟩
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  decide +kernel
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 1163555217
noncomputable def c34t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ec0cc0f233cbcf23037c0d00c00c13304332
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c34t⟩
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  decide +kernel
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 8907555217
noncomputable def c35tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc80f23334f0d0334fcd3f040c1330433000c0c303cc0c0d
noncomputable def c35tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cfcc3f00f0c3f0cf3fcccf3cfcf3330c3b033c3cc00f
noncomputable def c35t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c35tl c35tr
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c35t⟩
theorem c35tl_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tl.values = true := by
  decide +kernel
theorem c35tr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tr.values = true := by
  decide +kernel
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c35tl c35tr (by decide +kernel) c35tl_closed c35tr_closed
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 21707555217
noncomputable def c36tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd0f343c13f04c0d3fc00c100c0cf00fc0cc1
noncomputable def c36tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ff0c3b0330cc80f20fc8cf3
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c36t⟩
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tl.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tr.values = true := by
  decide +kernel
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 75571297
noncomputable def c37t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cc80f20c38cc100c000c0304c0d
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c37t⟩
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  decide +kernel
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 267571297
noncomputable def c38t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cc80f20c38cc100c000c0304c0d
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c38t⟩
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  decide +kernel
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 715571297
noncomputable def c39tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c1033040c0c0ffc0000c0030430f00f3c00330000c0303003cc033f0
noncomputable def c39tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33303ccc030e003c80cf2000cc03cd03f343f0d0c034330d003340332
noncomputable def c39t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c39tl c39tr
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c39t⟩
theorem c39tl_closed : every (GhostNGram.checkLocal c39M c39S 2) c39tl.values = true := by
  decide +kernel
theorem c39tr_closed : every (GhostNGram.checkLocal c39M c39S 2) c39tr.values = true := by
  decide +kernel
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 2) c39t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c39tl c39tr (by decide +kernel) c39tl_closed c39tr_closed
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 907571297
noncomputable def c40t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cc0f20c380333304c0d00c000c0304332
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c40t⟩
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  decide +kernel
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 267571397
noncomputable def c41t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cc80f20c38cc100c000c0304c0d
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c41t⟩
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  decide +kernel
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 843571397
noncomputable def c42tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccbc320ccb032303403230c8cc103070c13004030003300cf007cc1
noncomputable def c42tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33c0ccc33fc3b30e3c38033f03b00e303b0f2fcc80f2003830e
noncomputable def c42t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c42tl c42tr
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c42t⟩
theorem c42tl_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tl.values = true := by
  decide +kernel
theorem c42tr_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tr.values = true := by
  decide +kernel
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c42tl c42tr (by decide +kernel) c42tl_closed c42tr_closed
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 907571397
noncomputable def c43t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cc0f20c380333304c0d00c000c0304332
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c43t⟩
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  decide +kernel
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 75571497
noncomputable def c44t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c33203c830e0304cc100c303000f0c0d
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c44t⟩
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  decide +kernel
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 267571497
noncomputable def c45tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3323307cc130340c100c003cc0f30c1
noncomputable def c45tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc033c38003c00c30e3cc80f2c3cb30e
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c45t⟩
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tl.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tr.values = true := by
  decide +kernel
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 715571497
noncomputable def c46tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc13cf3f3c0307c3c00c3c3000f033c
noncomputable def c46tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333cc0f23337ccd0cc830e
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c46t⟩
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tl.values = true := by
  decide +kernel
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tr.values = true := by
  decide +kernel
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 907571497
noncomputable def c47t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc0f20c38c333304c0d00c003c0304332
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c47t⟩
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  decide +kernel
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 843571597
noncomputable def c48tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc8f32c0c8c0d00c833233040c1c30703c00c003c3007cc1
noncomputable def c48tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf303ccf0efc3b0f30c38c0ef03800e03cb0f2c03b30e
noncomputable def c48t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c48tl c48tr
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c48t⟩
theorem c48tl_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tl.values = true := by
  decide +kernel
theorem c48tr_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tr.values = true := by
  decide +kernel
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c48tl c48tr (by decide +kernel) c48tl_closed c48tr_closed
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 5195595217
noncomputable def c49t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03c830e000cc0d00c00c13304332
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c49t⟩
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  decide +kernel
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 5835595217
noncomputable def c50tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcd0030430c10c03433f0000c030300c3c03ff0
noncomputable def c50tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c033303ccc030e03f340332003c80033
noncomputable def c50t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c50tl c50tr
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c50t⟩
theorem c50tl_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tl.values = true := by
  decide +kernel
theorem c50tr_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tr.values = true := by
  decide +kernel
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 2) c50t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c50tl c50tr (by decide +kernel) c50tl_closed c50tr_closed
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 14347595217
noncomputable def c51t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c03f03c830e0c0cc0d03340c100c0c303304332
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c51t⟩
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  decide +kernel
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 17995595217
noncomputable def c52t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0f20c38c033304c0d00c30300304332
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c52t⟩
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  decide +kernel
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 75611297
noncomputable def c53tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7cc130f4cfd03070c100c3c30f030cc1
noncomputable def c53tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00f30e3c3bf0e03cb0f2ccc8f32fcc830e
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c53t⟩
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tl.values = true := by
  decide +kernel
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tr.values = true := by
  decide +kernel
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 139611297
noncomputable def c54tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd00c8c3d3307cc133f4c010307c0c00c3c3000070c1
noncomputable def c54tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0ec00f30ec03830e3c380f2c3c8f320ccb332fcc800e
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c54t⟩
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tl.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tr.values = true := by
  decide +kernel
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 203611297
noncomputable def c55tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f4032f304c3d33f40c1c307c0c00c3c303004cc1
noncomputable def c55tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc3b0030c3b30e3c3b0f2003bf32ccc8f3203cb00e
noncomputable def c55t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c55tl c55tr
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c55t⟩
theorem c55tl_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tl.values = true := by
  decide +kernel
theorem c55tr_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tr.values = true := by
  decide +kernel
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c55tl c55tr (by decide +kernel) c55tl_closed c55tr_closed
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 267611297
noncomputable def c56tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ccbcc130f4cfd03070c100c3c30f030cc1
noncomputable def c56tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00cf0efc38003c3c830e3ccbf3203cb30e
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c56t⟩
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tl.values = true := by
  decide +kernel
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tr.values = true := by
  decide +kernel
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 395611297
noncomputable def c57t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300303c830ef3f40fd33f43323307c0c0307c3000c0c303030c3d
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c57t⟩
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  decide +kernel
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 459611297
noncomputable def c58tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcb03233f7cc130f7cfdc307c010307c0c00c3c303004cc1
noncomputable def c58tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc3b003cc3bc0e0c38f0ec03b0f2003bf32ccc8f3203c8c0e
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c58t⟩
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tl.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tr.values = true := by
  decide +kernel
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 523611297
noncomputable def c59tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3200cb03233f7cc130f7cfdc307c010307c0c00c3c303004cc1
noncomputable def c59tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30033c3bf0e0c38c0ef03b30e00380f2c3c8f320ccb332fccb00e
noncomputable def c59t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c59tl c59tr
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c59t⟩
theorem c59tl_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tl.values = true := by
  decide +kernel
theorem c59tr_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tr.values = true := by
  decide +kernel
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c59tl c59tr (by decide +kernel) c59tl_closed c59tr_closed
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 715611297
noncomputable def c60tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fd3307cc130f7c0c0307c3000c0c3030330c1
noncomputable def c60tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc3b0330c3b30e3c3bf3203cb332f3f43323ccb0f2
noncomputable def c60t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c60tl c60tr
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c60t⟩
theorem c60tl_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tl.values = true := by
  decide +kernel
theorem c60tr_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tr.values = true := by
  decide +kernel
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c60tl c60tr (by decide +kernel) c60tl_closed c60tr_closed
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 779611297
noncomputable def c61tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f4032f304c3d33f40c1c307c0c00c3c303004cc1
noncomputable def c61tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc3b0330c3b30e3c3b0f2003bf32ccc8f3203cb00e
noncomputable def c61t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c61tl c61tr
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c61t⟩
theorem c61tl_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tl.values = true := by
  decide +kernel
theorem c61tr_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tr.values = true := by
  decide +kernel
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c61tl c61tr (by decide +kernel) c61tl_closed c61tr_closed
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 843611297
noncomputable def c62tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3200cb03233f7cc130f7cfdc307c010307c0c00c3c303004cc1
noncomputable def c62tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc3b033cc3bc0e0c38f0ec03b0f2003bf32ccc8f3203c8c0e
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c62t⟩
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tl.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tr.values = true := by
  decide +kernel
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 907611297
noncomputable def c63tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ccbcc130f4cfd03070c100c3c30f030cc1
noncomputable def c63tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0ccf0efc3b033c3c830e3ccbf3203cb30e
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c63t⟩
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tl.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tr.values = true := by
  decide +kernel
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 1099611297
noncomputable def c64tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7cc130f4cfd03070c100c3c30f030cc1
noncomputable def c64tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cf30e3c3bf0e03cb0f2ccc8f32fcc830e
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c64t⟩
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tl.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tr.values = true := by
  decide +kernel
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 1163611297
noncomputable def c65t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033f3c830e03cbcfd0cc8cf2f0f4cc130f7c0c00c3c300304cfd
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c65t⟩
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  decide +kernel
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 75611497
noncomputable def c66tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f4cc1f304c3df0f00c100c3030f0c30c1
noncomputable def c66tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00f30e3c3bf0e03cb0f2ccc8f32fcc830e
noncomputable def c66t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c66tl c66tr
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c66t⟩
theorem c66tl_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tl.values = true := by
  decide +kernel
theorem c66tr_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tr.values = true := by
  decide +kernel
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c66tl c66tr (by decide +kernel) c66tl_closed c66tr_closed
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 139611497
noncomputable def c67tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c8032c0c8cfdf304c3df3f70c1f0040c1c004030f0c3c3c3004cc1
noncomputable def c67tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c033c3bf0e0c38c0ef03b30e00380f2c3c8f320ccb332fccb00e
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c67t⟩
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tl.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tr.values = true := by
  decide +kernel
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 203611497
noncomputable def c68tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c8cfdf304c3df3f40c1c307c3c00c3c303004cc1
noncomputable def c68tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc3bc030c3b30e3c3b0f2003bf32ccc8f3203cb00e
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c68t⟩
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tl.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tr.values = true := by
  decide +kernel
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 267611497
noncomputable def c69tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ccbcc130f4cfd03070c100c3c30f0f0cc1
noncomputable def c69tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003f00cf0efc38003c3c830e3ccbf3203cb30e
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c69t⟩
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tl.values = true := by
  decide +kernel
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tr.values = true := by
  decide +kernel
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 395611497
noncomputable def c70t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ef00c33233f7cfd03c80c13304c3c00c3c30f0f0c3d
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c70t⟩
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  decide +kernel
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 459611497
noncomputable def c71t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ef00c33233f7cfd03c8cc130f7c3c00c3c300307c3d
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c71t⟩
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  decide +kernel
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 523611497
noncomputable def c72tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c8332f3f4c3d33f403233040c1c307c3c00c3c303007cc1
noncomputable def c72tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0ef00f30ef03830e3c3800ec0380f23ccbf32c3c8c0e
noncomputable def c72t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c72tl c72tr
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c72t⟩
theorem c72tl_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tl.values = true := by
  decide +kernel
theorem c72tr_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tr.values = true := by
  decide +kernel
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c72tl c72tr (by decide +kernel) c72tl_closed c72tr_closed
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 715611497
noncomputable def c73t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3bc33f3f433203c8cc130f7c3c00c3c300304cfd
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c73t⟩
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  decide +kernel
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 779611497
noncomputable def c74tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcb03233f7cc130f7cfdc307c010307c3c00c3c303004cc1
noncomputable def c74tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc3bc33cc3bc0e0c38f0ec03b0f2003bf32ccc8f3203c8c0e
noncomputable def c74t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c74tl c74tr
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c74t⟩
theorem c74tl_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tl.values = true := by
  decide +kernel
theorem c74tr_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tr.values = true := by
  decide +kernel
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c74tl c74tr (by decide +kernel) c74tl_closed c74tr_closed
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 843611497
noncomputable def c75tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3200cb03233f7cc130f7cfdc307c010307c3c00c3c303004cc1
noncomputable def c75tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc3bc33cc3bc0e0c38f0ec03b0f2003bf32ccc8f3203c8c0e
noncomputable def c75t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c75tl c75tr
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c75t⟩
theorem c75tl_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tl.values = true := by
  decide +kernel
theorem c75tr_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tr.values = true := by
  decide +kernel
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c75tl c75tr (by decide +kernel) c75tl_closed c75tr_closed
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 907611497
noncomputable def c76t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3bc33f3f433203c8cc130f7c3c00c3c300304cfd
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c76t⟩
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  decide +kernel
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 1099611497
noncomputable def c77t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3bc33f3f433203c8cc130f7c3c00c3c300304cfd
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c77t⟩
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  decide +kernel
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 1163611497
noncomputable def c78tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x320cc8cfdf304c3df3f40c1c307c3c00c3c303004cc1
noncomputable def c78tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccef0cff0ecc38f0e333800ec0380f23ccbf32c3c830e
noncomputable def c78t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c78tl c78tr
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c78t⟩
theorem c78tl_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tl.values = true := by
  decide +kernel
theorem c78tr_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tr.values = true := by
  decide +kernel
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c78tl c78tr (by decide +kernel) c78tl_closed c78tr_closed
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 75635217
noncomputable def c79tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3332f304c3d0ccb0c100c30300304cc1
noncomputable def c79tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cf0efc3830efcc80f2c3cb30e
noncomputable def c79t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c79tl c79tr
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c79t⟩
theorem c79tl_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tl.values = true := by
  decide +kernel
theorem c79tr_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tr.values = true := by
  decide +kernel
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c79tl c79tr (by decide +kernel) c79tl_closed c79tr_closed
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 139635217
noncomputable def c80tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c8332c0c8c3d00c8c3233040c1c304c0100c3001f007cc1
noncomputable def c80tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0ef00f30ef03830e3c3800ec0380f23ccbf32c3c8c0e
noncomputable def c80t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c80tl c80tr
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c80t⟩
theorem c80tl_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tl.values = true := by
  decide +kernel
theorem c80tr_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tr.values = true := by
  decide +kernel
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c80tl c80tr (by decide +kernel) c80tl_closed c80tr_closed
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 203635217
noncomputable def c81tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332ccc8c3d00cb032c304cc100c0c010307cc1
noncomputable def c81tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00f30e3c3bf0e003b00efcc80f2c3c830e
noncomputable def c81t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c81tl c81tr
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c81t⟩
theorem c81tl_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tl.values = true := by
  decide +kernel
theorem c81tr_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tr.values = true := by
  decide +kernel
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c81tl c81tr (by decide +kernel) c81tl_closed c81tr_closed
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 267635217
noncomputable def c82tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3230f4332ccc8cc100c00c1c307cc1
noncomputable def c82tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03fc38003c00f30e03cb0f20c38f0e
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c82t⟩
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tl.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tr.values = true := by
  decide +kernel
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 395635237
noncomputable def c83t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c33203c830e0304cc100c30303030c3d
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c83t⟩
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  decide +kernel
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 395635257
noncomputable def c84tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb0323307cc130f7c01030700100c0c0c30070c1
noncomputable def c84tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3bc03303830ecc3b0f20038f320ccb33203cb00e
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c84t⟩
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tl.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tr.values = true := by
  decide +kernel
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 395635277
noncomputable def c85tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cbcc130f403203070c100c0c0c3004cc1
noncomputable def c85tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c30ecc38f0ec3c800eccc8f3203cb00e
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c85t⟩
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tl.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tr.values = true := by
  decide +kernel
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 395635337
noncomputable def c86t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c33203c830e0304cc100c000c3030c3d
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c86t⟩
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  decide +kernel
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 395635357
noncomputable def c87t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00c30e300c0f200c8332003803d0304cc100040300030c0c3004c3d
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c87t⟩
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  decide +kernel
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 395635377
noncomputable def c88t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3bc030cc80f20038cc130f4c0100c0c0c0304032
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c88t⟩
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  decide +kernel
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 395635457
noncomputable def c89tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0c8cc1f304c3df0040c100c0c3c30070c1
noncomputable def c89tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ef00cc0e0c3b30ec3c800eccc8f3203cb00e
noncomputable def c89t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c89tl c89tr
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c89t⟩
theorem c89tl_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tl.values = true := by
  decide +kernel
theorem c89tr_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tr.values = true := by
  decide +kernel
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c89tl c89tr (by decide +kernel) c89tl_closed c89tr_closed
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 395635477
noncomputable def c90tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c833200cbcc130f7032c307c010307c3c00c0c3c3004cc1
noncomputable def c90tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0ef00f30ef03830e3c3800ec0380f23ccbf32c3c8c0e
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c90t⟩
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tl.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tr.values = true := by
  decide +kernel
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 395635497
noncomputable def c91t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c030cc80f20c38cc100c0c3c0304c3d
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c91t⟩
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  decide +kernel
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 395635577
noncomputable def c92t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcef00c00e0cc80f20c38cc130f4c0100c0c3c0304032
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c92t⟩
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  decide +kernel
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 459635217
noncomputable def c93t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c0f20c38c3d00c00c13304332
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c93t⟩
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  decide +kernel
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 523635217
noncomputable def c94tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc8c3d00cb032c304cc100c0c010307cc1
noncomputable def c94tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c30ecc38f0e003b00e3cc80f2c3c8c0e
noncomputable def c94t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c94tl c94tr
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c94t⟩
theorem c94tl_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tl.values = true := by
  decide +kernel
theorem c94tr_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tr.values = true := by
  decide +kernel
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c94tl c94tr (by decide +kernel) c94tl_closed c94tr_closed
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 1867635217
noncomputable def c95t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f20c3bc033304c3d00c30300304332
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c95t⟩
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  decide +kernel
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 14667635217
noncomputable def c96t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fc30e0cc80f2f00cc3d33f40c100c3c303307cfd
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c96t⟩
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  decide +kernel
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 1995635217
noncomputable def c97tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ccbcc130f4cfd03070c100c3030f0c0cc1
noncomputable def c97tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cf0efc3bc33c3c830e3ccbf3203cb30e
noncomputable def c97t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c97tl c97tr
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c97t⟩
theorem c97tl_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tl.values = true := by
  decide +kernel
theorem c97tr_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tr.values = true := by
  decide +kernel
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c97tl c97tr (by decide +kernel) c97tl_closed c97tr_closed
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 3275635217
noncomputable def c98tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cb03230cbcfd30f4cfd00c8cc103070c13004030f0c3001f007cc1
noncomputable def c98tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ffc3bc33cc3bc0e0c38f0ec03b0f2003bf32ccc8f3203c8c0e
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c98t⟩
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tl.values = true := by
  decide +kernel
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tr.values = true := by
  decide +kernel
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 4555635217
noncomputable def c99tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30320ccbcfd30f4cfd00cb0c13304c0100c3c300307cc1
noncomputable def c99tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc0fcc38f0efc3800ec0380f23ccbf32c3c830e
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c99t⟩
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tl.values = true := by
  decide +kernel
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tr.values = true := by
  decide +kernel
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 5835635217
noncomputable def c100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ccb0fd30f40fd33f70c13307c3000c0c300307cc1
noncomputable def c100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ffc3b033f0cc30ecc380f23ccbf32c3c8f0e
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c100t⟩
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tl.values = true := by
  decide +kernel
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tr.values = true := by
  decide +kernel
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 9675635217
noncomputable def c101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f03c0f2f3f43320c38c3df0f40c100c3c303304cfd
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c101t⟩
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  decide +kernel
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 10955635217
noncomputable def c102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccb33200c8cfdf3f7032f3070c13304c0100c3c300304c3d
noncomputable def c102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f03cf0e0c3b30efc3b00e303b0f2fcc80f2003bc0e
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c102t⟩
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tl.values = true := by
  decide +kernel
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tr.values = true := by
  decide +kernel
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 12235635217
noncomputable def c103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4c3d03f40c100c0c30f0c0cc1
noncomputable def c103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c0330cc80f20c3bc33
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c103t⟩
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tl.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tr.values = true := by
  decide +kernel
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 14795635217
noncomputable def c104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc3f0cc80f20c38c3d33f40c100c3c303307cfd
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c104t⟩
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  decide +kernel
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 16075635217
noncomputable def c105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c8332f3f4c3d33f403233040c1c304c0100c3c30f007cc1
noncomputable def c105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3f3c3830ecc3bf0e303800ec0380f23ccbf32c3cbc0e
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c105t⟩
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tl.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tr.values = true := by
  decide +kernel
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 17355635217
noncomputable def c106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x332c0cbc32f3f4c3d33f403233040c1c304c0100c3c30f007cc1
noncomputable def c106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3f3c3830ecc3bf0e303800ec0380f23ccbf32c3cbc0e
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c106t⟩
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tl.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tr.values = true := by
  decide +kernel
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 18635635217
noncomputable def c107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc3f0cc80f20c38c3d33f40c100c3c303307cfd
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c107t⟩
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  decide +kernel
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 22475635217
noncomputable def c108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc3f0cc80f20c38c3d33f40c100c3c303307cfd
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c108t⟩
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  decide +kernel
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 23755635217
noncomputable def c109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332cccbcfd30f4cfd00cb0c13304c0100c3c300307cc1
noncomputable def c109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0fccce3c3bf0ef33b00e0c3b0f2fcc80f2003b30e
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c109t⟩
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tl.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tr.values = true := by
  decide +kernel
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 779635217
noncomputable def c110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb33230f4032c0cb0c13307c0100c0c010307cc1
noncomputable def c110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc3bc330c3b30e3c3b00e303b0f2fcc80f2003bc0e
noncomputable def c110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c110tl c110tr
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c110t⟩
theorem c110tl_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tl.values = true := by
  decide +kernel
theorem c110tr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tr.values = true := by
  decide +kernel
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c110tl c110tr (by decide +kernel) c110tl_closed c110tr_closed
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 843635217
noncomputable def c111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332cccb03230f4032f0cb0c13307c0100c0c010307cc1
noncomputable def c111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc3bc330c3b30e3c3b00e303b0f2fcc80f2003bc0e
noncomputable def c111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c111tl c111tr
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c111t⟩
theorem c111tl_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tl.values = true := by
  decide +kernel
theorem c111tr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tr.values = true := by
  decide +kernel
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c111tl c111tr (by decide +kernel) c111tl_closed c111tr_closed
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 907635217
noncomputable def c112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc0f20c38c3d00c00c13304332
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c112t⟩
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  decide +kernel
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 1035635237
noncomputable def c113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f4cc1f3040c100c300c33330c1
noncomputable def c113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf30e3c3b0f2ccc8f3203c830e
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c113t⟩
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tl.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tr.values = true := by
  decide +kernel
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 1035635257
noncomputable def c114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f4cc1f30403d33300c100c00ccc3330c1
noncomputable def c114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cf30e3c38c3303cb0f20ccb3323cc830e
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c114t⟩
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tl.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tr.values = true := by
  decide +kernel
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 1035635277
noncomputable def c115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccbcc130f403203070c100c0ccc3004cc1
noncomputable def c115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330c3b30e3c3800e3cc80f2c3cb00e
noncomputable def c115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c115tl c115tr
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c115t⟩
theorem c115tl_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tl.values = true := by
  decide +kernel
theorem c115tr_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tr.values = true := by
  decide +kernel
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c115tl c115tr (by decide +kernel) c115tl_closed c115tr_closed
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 1035635337
noncomputable def c116tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303d0f0f430c10ff3000c10f30430cc0f330030c000c00c3003c3033cc
noncomputable def c116tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f33ffccf0f33ccccff333f3cc030e3c0cc00f20fcf40332033c8fc33
noncomputable def c116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c116tl c116tr
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c116t⟩
theorem c116tl_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tl.values = true := by
  decide +kernel
theorem c116tr_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tr.values = true := by
  decide +kernel
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 2) c116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c116tl c116tr (by decide +kernel) c116tl_closed c116tr_closed
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 1035635377
noncomputable def c117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330cc80f20c38cc100c0ccc0304c3d
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c117t⟩
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  decide +kernel
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 1035635457
noncomputable def c118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ef0cfc3d0cc80f20304cc100c0cfcf3f0c3d
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c118t⟩
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  decide +kernel
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 1035635477
noncomputable def c119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8332f304c3d00c80c1c307cfc00c0cfc3004cc1
noncomputable def c119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc3bc330c3b30e3c3800ec0380f23ccbf32c3cbc0e
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c119t⟩
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tl.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tr.values = true := by
  decide +kernel
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 1035635577
noncomputable def c120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3bc330c380f200380ce00c8cc130f4c0100c0cfc0304332
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c120t⟩
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  decide +kernel
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 2379635217
noncomputable def c121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc8c3d33f7cfdc304cc100c30300307cc1
noncomputable def c121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cf0efc3bc33c3c830e3ccbf3203cb30e
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c121t⟩
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tl.values = true := by
  decide +kernel
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tr.values = true := by
  decide +kernel
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 15179635217
noncomputable def c122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc3f0cc80f20c38c3d33f40c100c3c303307cfd
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c122t⟩
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  decide +kernel
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 1163635217
noncomputable def c123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc8c3d00c8332c304cc100c0c010307cc1
noncomputable def c123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33cc38f0e333b00e03cb0f2003830e
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c123t⟩
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tl.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tr.values = true := by
  decide +kernel
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 1291651297
noncomputable def c124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cc80f20c38cc100c00cc0304c3d
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c124t⟩
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  decide +kernel
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 14091651297
noncomputable def c125tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xc5abd6f5b2000c007d6d85c97d6f5b22b25807d6c8c5aa01f5b22b25f5bd6c80030dea6d1000c0009b4400303ea6d12b258000180000000006017258000180c5aa0000601725807d6c8
noncomputable def c125tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x92e4000fab6d590003ead0622000123716ab7ad9740000000c80400380037115c96deb65d2b258fad974c5aa3eb65d316a80039745c96000e5d2b2580039745c963eb65d2b25b7ad974
noncomputable def c125tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3344684760) c125tll c125tlr
noncomputable def c125trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x190e0800075ba382000e3eb5da40000fadd610000deb7584003b7ad769062c3eb7b54188f5bd4b5062c000fb56d5937adeadb5643eb7ab64b937adead062201f52d418b37aded5
noncomputable def c125trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x24b975bd5b7b565d6f56de4b9007d5b7062c01f6a9c18b75bdaa7b56401f56de4b9000058fb564000163c00c0fad8ba0001d6bb07800c00038ba0030deb62e818b0000aa7
noncomputable def c125tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 453662) c125trl c125trr
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2523578162861) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x3ade807d6f5a3eb40018000), (unpackWindows 8 3 5 0x300c5b16adab292e5592d7258000), c125t⟩
theorem c125tll_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tll.values = true := by
  decide +kernel
theorem c125tlr_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tlr.values = true := by
  decide +kernel
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3344684760) c125tll c125tlr (by decide +kernel) c125tll_closed c125tlr_closed
theorem c125trl_closed : every (GhostNGram.checkLocal c125M c125S 2) c125trl.values = true := by
  decide +kernel
theorem c125trr_closed : every (GhostNGram.checkLocal c125M c125S 2) c125trr.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 453662) c125trl c125trr (by decide +kernel) c125trl_closed c125trr_closed
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 2) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2523578162861) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 1291651497
noncomputable def c126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c33203c830e0304cc100c303003f0c3d
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c126t⟩
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  decide +kernel
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 843651597
noncomputable def c127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccbf320cc8c3d00cb33233040c1c3070fc00c00fc3007cc1
noncomputable def c127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f3333bccecfcf30e3c3b00ec3c800e0c3bf0e
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c127t⟩
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tl.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tr.values = true := by
  decide +kernel
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 1291675257
noncomputable def c128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30e033c0f200c833200380c1330400100c000c3004c3d
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c128t⟩
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  decide +kernel
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 5195675217
noncomputable def c129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c30e000c00f30f433200c00c133040f2
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c129t⟩
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  decide +kernel
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 14091675257
noncomputable def c130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303230c8c3d3307cc100cbc01030700100c0c0c30070c1
noncomputable def c130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff0c3b30e3c3800ec0380f2ccc8f32c3c8c0e
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c130t⟩
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tl.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tr.values = true := by
  decide +kernel
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 14091675437
noncomputable def c131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3df3f00c13307c3c00c3c3030f0cfc
noncomputable def c131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffc30ef3f433203c80ff
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c131t⟩
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tl.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tr.values = true := by
  decide +kernel
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 17995675217
noncomputable def c132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc8c3d0ccb332c304cc100c30300307cc1
noncomputable def c132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ffc0330fc0ffcc38f0e03cb0f20c3bf0e
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c132t⟩
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tl.values = true := by
  decide +kernel
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tr.values = true := by
  decide +kernel
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 18635675217
noncomputable def c133tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf233f7cfd0cc8cc100c3c300304c3d
noncomputable def c133tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0ccc3ff0fccff
noncomputable def c133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c133tl c133tr
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c133t⟩
theorem c133tl_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tl.values = true := by
  decide +kernel
theorem c133tr_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tr.values = true := by
  decide +kernel
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c133tl c133tr (by decide +kernel) c133tl_closed c133tr_closed
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 78723257
noncomputable def c134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c30cc800e0c380c1330400100c000c3004032
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c134t⟩
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  decide +kernel
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 78723277
noncomputable def c135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3030c332003830e0304cc100c000c3004032
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c135t⟩
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  decide +kernel
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 78723297
noncomputable def c136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c30e000ccc100c000c0304332
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c136t⟩
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  decide +kernel
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 78747437
noncomputable def c137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3030c332003830e0304cc100c0c3000f00cd
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c137t⟩
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  decide +kernel
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 78827437
noncomputable def c138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd3307cc103f40c100c0c3000f30c1
noncomputable def c138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c33c3b003030c30eccc8f32303b30e
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c138t⟩
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tl.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tr.values = true := by
  decide +kernel
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 78723457
noncomputable def c139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c00e0c380030304cc100c003c3004332
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c139t⟩
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  decide +kernel
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 78723477
noncomputable def c140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3323307cc130c80c100c003cf0070c1
noncomputable def c140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30f003030f30e3cc8c0e0c38f0e
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c140t⟩
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tl.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tr.values = true := by
  decide +kernel
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 78723497
noncomputable def c141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30cc830e300c0c100c303000f0cc1
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c141t⟩
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  decide +kernel
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 78747577
noncomputable def c142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332cccbcc1303703203070c100c003c3004cc1
noncomputable def c142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30cf0e000c0c3c03830e03cb0f2003b30e
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c142t⟩
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tl.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tr.values = true := by
  decide +kernel
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 78755577
noncomputable def c143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3332f304c0d0ccb0c100c003c0304cc1
noncomputable def c143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30f003030f30e03cb0f20c38f0e
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c143t⟩
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tl.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tr.values = true := by
  decide +kernel
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 78827577
noncomputable def c144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f3230f7c320ccb0c13307c0100c003c0307cc1
noncomputable def c144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3c30cf0efc3b003f03830e03cb0f2303b30e
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c144t⟩
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tl.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tr.values = true := by
  decide +kernel
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 78835577
noncomputable def c145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccbcc130f433203070c100c303000f0cc1
noncomputable def c145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30ff0ef00c0c30c3b30efcc80f2c3c8f0e
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c145t⟩
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tl.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tr.values = true := by
  decide +kernel
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 142731217
noncomputable def c146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc30cc830e3304030030400d
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c146t⟩
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  decide +kernel
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 142747217
noncomputable def c147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c30cc800e0c38cc10034c0100c00010304032
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c147t⟩
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  decide +kernel
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 142755217
noncomputable def c148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c30cc800e0c38cc10034c0100c00010304032
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c148t⟩
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  decide +kernel
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 142811277
noncomputable def c149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fd3307cc100f4c010304c0c00c0c3000070c1
noncomputable def c149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f0c3cc38f0e000c00ec03b332c0c83323cc830e
noncomputable def c149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c149tl c149tr
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c149t⟩
theorem c149tl_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tl.values = true := by
  decide +kernel
theorem c149tr_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tr.values = true := by
  decide +kernel
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c149tl c149tr (by decide +kernel) c149tl_closed c149tr_closed
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 142811297
noncomputable def c150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd00c803d3307cc103f4c010304c0c00c0c3000070c1
noncomputable def c150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f0c33c38003c00f00e0c38f320ccb332003b30e
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c150t⟩
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tl.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tr.values = true := by
  decide +kernel
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 142811477
noncomputable def c151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c8032c0c80fdf30403dc3f70c1f0040c1000403030c0c3c3004cc1
noncomputable def c151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c3c00c0c3fc3b30e3c38003f03b00e303bf32ccc8f32003830e
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c151t⟩
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tl.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tr.values = true := by
  decide +kernel
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 142811497
noncomputable def c152tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304c01f00400100c0c3030f3001
noncomputable def c152tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8032c0c80fd3307cc100f70fd
noncomputable def c152tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c152tll c152tlr
noncomputable def c152trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03b00e303bf320ccb3323cc800e
noncomputable def c152trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30fc03030c003cc38f0efc3b003
noncomputable def c152tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c152trl c152trr
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c152t⟩
theorem c152tll_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tll.values = true := by
  decide +kernel
theorem c152tlr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tlr.values = true := by
  decide +kernel
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c152tll c152tlr (by decide +kernel) c152tll_closed c152tlr_closed
theorem c152trl_closed : every (GhostNGram.checkLocal c152M c152S 1) c152trl.values = true := by
  decide +kernel
theorem c152trr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152trr.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c152trl c152trr (by decide +kernel) c152trl_closed c152trr_closed
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 142827217
noncomputable def c153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8c32f30403d00c80c1c304c0100c0001f004cc1
noncomputable def c153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f0c33c38003c00cc0e0c3800eccc8f32c03b30e
noncomputable def c153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c153tl c153tr
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c153t⟩
theorem c153tl_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tl.values = true := by
  decide +kernel
theorem c153tr_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tr.values = true := by
  decide +kernel
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c153tl c153tr (by decide +kernel) c153tl_closed c153tr_closed
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 142835217
noncomputable def c154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303230c803d3307cc100cbc01030700100c000130070c1
noncomputable def c154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3c30f0033c38003300cc0e0c3800eccc8f32c03b30e
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c154t⟩
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tl.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tr.values = true := by
  decide +kernel
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 1422867217
noncomputable def c155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3003c0f20c380ce00f4c3d00c00c13304332
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c155t⟩
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  decide +kernel
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 206723217
noncomputable def c156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c00e0c38003330403200c0c010304332
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c156t⟩
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  decide +kernel
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 1550723217
noncomputable def c157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0c380c333040300304332
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c157t⟩
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  decide +kernel
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 2830723217
noncomputable def c158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c00f003830e000ccc100c8c0100c00010304332
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c158t⟩
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  decide +kernel
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 4110723217
noncomputable def c159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3003c00e0c38003330403200c0c010304332
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c159t⟩
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  decide +kernel
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 14350739217
noncomputable def c160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f000c0c300380320cc830e00340c1330400100c0c3030040cd
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c160t⟩
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  decide +kernel
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 14350747217
noncomputable def c161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc300fc00e0c3800333040cd00c0c300304332
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c161t⟩
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  decide +kernel
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 14350755217
noncomputable def c162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0cc830e030ccc100c0c3003040cd
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c162t⟩
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  decide +kernel
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 14350771217
noncomputable def c163tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c10330433f00ffc000c103cc030f0000c0303000cc03cf0
noncomputable def c163tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc0cc3000fc033f00cc8030e0033403cd03f3400c3
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c163t⟩
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tl.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tr.values = true := by
  decide +kernel
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 2) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 14350779217
noncomputable def c164t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30c003f00c3803320303803030033400c10c3040301000c030300cc040c32
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c164t⟩
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 2) c164t.values = true := by
  decide +kernel
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 14350787217
noncomputable def c165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0cc830e030ccc100c0c3003040cd
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c165t⟩
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  decide +kernel
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 14350795217
noncomputable def c166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc30e0c0c0c333040cd00c0c300304332
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c166t⟩
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  decide +kernel
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 14350819217
noncomputable def c167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd0ccbcc130f40fd03070c100c0c30f004cc1
noncomputable def c167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff003030f0c3cc38f0e3cc8c0e0c38003
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c167t⟩
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tl.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tr.values = true := by
  decide +kernel
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 14350827217
noncomputable def c168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc80fdc3f4332c304cc100c0c300307cc1
noncomputable def c168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc00c0c3c30cf0e303830ecc38003
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c168t⟩
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tl.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tr.values = true := by
  decide +kernel
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 14350835217
noncomputable def c169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f030c3320c3803f33f4cc103f7c3000c0c300307cfd
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c169t⟩
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  decide +kernel
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 15630723217
noncomputable def c170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc30e000c0c3330433200c0c01030400e
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c170t⟩
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  decide +kernel
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 16910723217
noncomputable def c171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3332f304c320ccb0c100c3c010304cc1
noncomputable def c171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc00c0c3c30cf0e303830ecc38003
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c171t⟩
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tl.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tr.values = true := by
  decide +kernel
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 23310731217
noncomputable def c172t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0f20c380c33304c0d00c30300304332
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c172t⟩
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  decide +kernel
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 718723237
noncomputable def c173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3320c380c100c30303030cc1
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c173t⟩
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  decide +kernel
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 718747257
noncomputable def c174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc334c323307cc10337c010304c0c00c0c30c0070c1
noncomputable def c174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3ccf0e00cf033303830eccc8f32003b30e
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c174t⟩
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tl.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tr.values = true := by
  decide +kernel
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 718827257
noncomputable def c175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f70c13307cc1c007c0100c0c3030300c1
noncomputable def c175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ccf0ec0cc0f3303830e0ccb3323ccb30e
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c175t⟩
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tl.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tr.values = true := by
  decide +kernel
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 718875257
noncomputable def c176tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f333001f007c0c00c0c303030ccc
noncomputable def c176tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8c32f0c80fd3307cc1c0f70fd
noncomputable def c176tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c176tll c176tlr
noncomputable def c176trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3b30e3c3bc0e3ccbf32303830e
noncomputable def c176trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcf303cf0f333cc3f3
noncomputable def c176tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c176trl c176trr
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c176t⟩
theorem c176tll_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tll.values = true := by
  decide +kernel
theorem c176tlr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tlr.values = true := by
  decide +kernel
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c176tll c176tlr (by decide +kernel) c176tll_closed c176tlr_closed
theorem c176trl_closed : every (GhostNGram.checkLocal c176M c176S 1) c176trl.values = true := by
  decide +kernel
theorem c176trr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176trr.values = true := by
  decide +kernel
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c176trl c176trr (by decide +kernel) c176trl_closed c176trr_closed
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 718731277
noncomputable def c177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3340323307cc10334c01030400c00c0c3030330c1
noncomputable def c177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cf30e3c38033003b00e0ccb3323cc830e
noncomputable def c177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c177tl c177tr
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c177t⟩
theorem c177tl_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tl.values = true := by
  decide +kernel
theorem c177tr_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tr.values = true := by
  decide +kernel
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c177tl c177tr (by decide +kernel) c177tl_closed c177tr_closed
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 718739277
noncomputable def c178tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cd3307cc10034c010304c0c00c0c3000070c1
noncomputable def c178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f3cc38f0e00cc00ec03b332c0c83323cc830e
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c178t⟩
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tl.values = true := by
  decide +kernel
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tr.values = true := by
  decide +kernel
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 718747277
noncomputable def c179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cdc0c8cc1f3040cd30040c100c0c3030330c1
noncomputable def c179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ccf0e00cc0f3c03830eccc8f32003b30e
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c179t⟩
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tl.values = true := by
  decide +kernel
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tr.values = true := by
  decide +kernel
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 718771277
noncomputable def c180tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3001cc004330ccc030cc0cccc30c330300300330000c03030c0cc0300c
noncomputable def c180tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc037330d0f3073cc13f3040cc1c330730c1c030430c13c304ccc1
noncomputable def c180tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c180tll c180tlr
noncomputable def c180trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3000e30038ccf2cccc8c0f20003b033230cc8c032c0337003200cc83332
noncomputable def c180trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33ccccf3c03ccc0f3033cc0033c00cc330ec0c38c30eccc3800f3
noncomputable def c180tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 782) c180trl c180trr
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x330ccc00), c180t⟩
theorem c180tll_closed : every (GhostNGram.checkLocal c180M c180S 2) c180tll.values = true := by
  decide +kernel
theorem c180tlr_closed : every (GhostNGram.checkLocal c180M c180S 2) c180tlr.values = true := by
  decide +kernel
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 2) c180tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c180tll c180tlr (by decide +kernel) c180tll_closed c180tlr_closed
theorem c180trl_closed : every (GhostNGram.checkLocal c180M c180S 2) c180trl.values = true := by
  decide +kernel
theorem c180trr_closed : every (GhostNGram.checkLocal c180M c180S 2) c180trr.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 2) c180tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 782) c180trl c180trr (by decide +kernel) c180trl_closed c180trr_closed
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 2) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 718779277
noncomputable def c181tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30c04330100c04300ccc00703010ffc033f0ccfc030f0000c03030cc3c33ff0
noncomputable def c181tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc033403cdcc30700c10c30400cd3fc043f01cfc070f013cc040f0133c0400c1
noncomputable def c181tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209665) c181tll c181tlr
noncomputable def c181trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300380c0ec0cc83c3200cc8c332c30c8c032030cb0fcd30f340fcd33f34cc32
noncomputable def c181trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf00f3c3cccc33303ccccf3300cccc30ec00cc030e330383c0ec0c3b0333
noncomputable def c181tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199694) c181trl c181trr
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197581) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xccc00), c181t⟩
theorem c181tll_closed : every (GhostNGram.checkLocal c181M c181S 2) c181tll.values = true := by
  decide +kernel
theorem c181tlr_closed : every (GhostNGram.checkLocal c181M c181S 2) c181tlr.values = true := by
  decide +kernel
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 2) c181tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209665) c181tll c181tlr (by decide +kernel) c181tll_closed c181tlr_closed
theorem c181trl_closed : every (GhostNGram.checkLocal c181M c181S 2) c181trl.values = true := by
  decide +kernel
theorem c181trr_closed : every (GhostNGram.checkLocal c181M c181S 2) c181trr.values = true := by
  decide +kernel
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 2) c181tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199694) c181trl c181trr (by decide +kernel) c181trl_closed c181trr_closed
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 2) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197581) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 718787277
noncomputable def c182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cdc0c8cc1f3040cd30040c100c0c3030330c1
noncomputable def c182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ccf0e00cc0f3c03830eccc8f32003b30e
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c182t⟩
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tl.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tr.values = true := by
  decide +kernel
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 718811277
noncomputable def c183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fdc0c8cc1f3040fd30040c100c0c3030330c1
noncomputable def c183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ccf0e00cc0f3c03830eccc8f32003b30e
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c183t⟩
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tl.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tr.values = true := by
  decide +kernel
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 718819277
noncomputable def c184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fdc0c8c3d3307cc103f7c010304c0c00c0c3030070c1
noncomputable def c184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f33c38033c0ccc0e0c3800eccc8f32c03b30e
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c184t⟩
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tl.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tr.values = true := by
  decide +kernel
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 718827277
noncomputable def c185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8332f3040fdc3f40c1c304c0c00c0c303004cc1
noncomputable def c185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3ccf0e00cf033303830e3cc800ec03b30e
noncomputable def c185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c185tl c185tr
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c185t⟩
theorem c185tl_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tl.values = true := by
  decide +kernel
theorem c185tr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tr.values = true := by
  decide +kernel
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c185tl c185tr (by decide +kernel) c185tl_closed c185tr_closed
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 718859277
noncomputable def c186tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc30400c1c030430c10c33330cc000c030300c0333001
noncomputable def c186tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0ccb00fd300c80332ccf04f3c1c0f04c3c10cf0400fd
noncomputable def c186tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c186tll c186tlr
noncomputable def c186trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c38030ec0c38c30e0fccb3f3203ccb0f3233cc8c00e
noncomputable def c186trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f3c03cc03f3c0fcf003333c383f0ecfc3800f3
noncomputable def c186tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200462) c186trl c186trr
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c186t⟩
theorem c186tll_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tll.values = true := by
  decide +kernel
theorem c186tlr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tlr.values = true := by
  decide +kernel
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c186tll c186tlr (by decide +kernel) c186tll_closed c186tlr_closed
theorem c186trl_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trl.values = true := by
  decide +kernel
theorem c186trr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trr.values = true := by
  decide +kernel
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200462) c186trl c186trr (by decide +kernel) c186trl_closed c186trr_closed
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 2) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 718875277
noncomputable def c187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3332c0c833203f4cc1f3070fd0307ccc3004c0c00c0c3033330c1
noncomputable def c187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fcc0f3c3cf3f3fc3b30e3c3b00efcc800e0c38033
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c187t⟩
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tl.values = true := by
  decide +kernel
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tr.values = true := by
  decide +kernel
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 718731297
noncomputable def c188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc334cc1f3040cd30300c100c0c3000330c1
noncomputable def c188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303cf30eccc8f320c38f0e
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c188t⟩
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tl.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tr.values = true := by
  decide +kernel
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 718739297
noncomputable def c189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd00c800d3307cc10334c010304c0c00c0c3000070c1
noncomputable def c189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f33c38033c0cf00e0c38f320ccb332003b30e
noncomputable def c189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c189tl c189tr
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c189t⟩
theorem c189tl_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tl.values = true := by
  decide +kernel
theorem c189tr_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tr.values = true := by
  decide +kernel
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c189tl c189tr (by decide +kernel) c189tl_closed c189tr_closed
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 718747297
noncomputable def c190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccbcc103370cd03070c100c0c303030cc1
noncomputable def c190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303cf30e3cc800e0c38f0e
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c190t⟩
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tl.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tr.values = true := by
  decide +kernel
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part136
