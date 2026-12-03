import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part018
noncomputable def c0M : Machine 4 := unpackMachine4 10307145427
noncomputable def c0tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d00f033c0004cc00000c003c00fc0
noncomputable def c0tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fc80c3033cf3200c8c320cc8cf2
noncomputable def c0t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c0tl c0tr
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c0t⟩
theorem c0tl_closed : every (GhostNGram.checkLocal c0M c0S 1) c0tl.values = true := by
  decide +kernel
theorem c0tr_closed : every (GhostNGram.checkLocal c0M c0S 1) c0tr.values = true := by
  decide +kernel
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c0tl c0tr (by decide +kernel) c0tl_closed c0tr_closed
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 111977427
noncomputable def c1tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30700130040c100f303c00030003000001
noncomputable def c1tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330cc03030f0c3c0c803e00f703d00cb03e
noncomputable def c1t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1tl c1tr
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1t⟩
theorem c1tl_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tl.values = true := by
  decide +kernel
theorem c1tr_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tr.values = true := by
  decide +kernel
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1tl c1tr (by decide +kernel) c1tl_closed c1tr_closed
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 124777427
noncomputable def c2tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf40c10f07ffc0ff0ffc0004cfcf0f00fc00f00003003c0030f3cfc
noncomputable def c2tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c30ff80c300f80f20fc80fefff43fd3ff4cfdf0f40fdf3f4032
noncomputable def c2t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2tl c2tr
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2t⟩
theorem c2tl_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tl.values = true := by
  decide +kernel
theorem c2tr_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tr.values = true := by
  decide +kernel
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2tl c2tr (by decide +kernel) c2tl_closed c2tr_closed
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 70385427
noncomputable def c3t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c303c8c3d00c80ce0004c3c03f3c000000c0000f003d
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3t⟩
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  decide +kernel
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 73585427
noncomputable def c4t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c303c8c3d00c80ce0004c3c03f3c000000c0000f003d
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4t⟩
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  decide +kernel
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 76785427
noncomputable def c5t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c303380c303c8c3d00c800e0004c3c03f3c000000c0000f003d
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c5t⟩
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  decide +kernel
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 86385427
noncomputable def c6tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf0f3cf30003c30f0f00fc03c000000c000c00cc0
noncomputable def c6tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc30f0c33203c80ce0cf4f3d000403d30f4032
noncomputable def c6t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c6tl c6tr
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c6t⟩
theorem c6tl_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tl.values = true := by
  decide +kernel
theorem c6tr_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tr.values = true := by
  decide +kernel
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c6tl c6tr (by decide +kernel) c6tl_closed c6tr_closed
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 89585427
noncomputable def c7t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c303380c300c803d30f40f20004c3c03f3c000000c0000f0301
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c7t⟩
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  decide +kernel
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 92785427
noncomputable def c8tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c3cf3cc000f0c3c3c03f000000c00f000cc0
noncomputable def c8tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc30f0c33203c80ce0cf4f3d000403d30f4032
noncomputable def c8t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c8tl c8tr
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c8t⟩
theorem c8tl_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tl.values = true := by
  decide +kernel
theorem c8tr_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tr.values = true := by
  decide +kernel
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c8tl c8tr (by decide +kernel) c8tl_closed c8tr_closed
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 95985427
noncomputable def c9tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x4c3c03f00c00000c00f00003c
noncomputable def c9tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c303030c0f200f4c3d00c80ce
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c9t⟩
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tl.values = true := by
  decide +kernel
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tr.values = true := by
  decide +kernel
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 102385427
noncomputable def c10t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c303c8c3d00c80fe0004c3c03f3c000000c0000f003d
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c10t⟩
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  decide +kernel
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 105585427
noncomputable def c11t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c303c8c3d00c80fe0004c3c03f3c000000c0000f003d
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c11t⟩
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  decide +kernel
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 118385427
noncomputable def c12tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffcfff3cfc03f0cfc0ff003c30f3c000000c000f03c3c
noncomputable def c12tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c3c303f8cfef3f803203c8c3d0c0403df0f43f2
noncomputable def c12t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c12tl c12tr
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c12t⟩
theorem c12tl_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tl.values = true := by
  decide +kernel
theorem c12tr_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tr.values = true := by
  decide +kernel
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c12tl c12tr (by decide +kernel) c12tl_closed c12tr_closed
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 121585427
noncomputable def c13t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c303f80c300c803d30f40f20004c3c03f3c000000c0000f03c1
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c13t⟩
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  decide +kernel
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 124785427
noncomputable def c14tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc00043fc33f3cfc3ff0c3cf0f3c000000c0000f00fc
noncomputable def c14tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc30f0cffef3f83fefff83f203f803230f7c3d03c8cfe
noncomputable def c14t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c14tl c14tr
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c14t⟩
theorem c14tl_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tl.values = true := by
  decide +kernel
theorem c14tr_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tr.values = true := by
  decide +kernel
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c14tl c14tr (by decide +kernel) c14tl_closed c14tr_closed
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 127985427
noncomputable def c15t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c303c8c3d00c80fe0004c3c03f3c000000c0000f003d
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c15t⟩
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  decide +kernel
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 7747041467
noncomputable def c16t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf3fc8f3233c80c330c800100c803c00003000cf0332
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c16t⟩
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  decide +kernel
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 9030241467
noncomputable def c17tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0100c8301c004c01cc040fcc3f003c0003000c0f0001
noncomputable def c17tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf0f0f3c33f0c0c3c30f0f230c80f23038cc3
noncomputable def c17t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c17tl c17tr
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c17t⟩
theorem c17tl_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tl.values = true := by
  decide +kernel
theorem c17tr_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tr.values = true := by
  decide +kernel
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c17tl c17tr (by decide +kernel) c17tl_closed c17tr_closed
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 9033441467
noncomputable def c18tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc8301cc04f01c3f0001000003c03f3001
noncomputable def c18tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33f3c33f0c0cf030f0c303cb0f230383c3
noncomputable def c18t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c18tl c18tr
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c18t⟩
theorem c18tl_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tl.values = true := by
  decide +kernel
theorem c18tr_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tr.values = true := by
  decide +kernel
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c18tl c18tr (by decide +kernel) c18tl_closed c18tr_closed
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 9036641467
noncomputable def c19tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb0320c073013c070fc000703c000003c03f3001
noncomputable def c19tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33c3c3cf0cfc3030f0c303cb0f23038cc3
noncomputable def c19t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c19tl c19tr
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c19t⟩
theorem c19tl_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tl.values = true := by
  decide +kernel
theorem c19tr_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tr.values = true := by
  decide +kernel
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c19tl c19tr (by decide +kernel) c19tl_closed c19tr_closed
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 9039841467
noncomputable def c20tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3230c8301cc04f01c3f0001000003c03f3001
noncomputable def c20tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33f3c33f0c0cf030f0c3c3c8c0ec00c3c3
noncomputable def c20t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c20tl c20tr
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c20t⟩
theorem c20tl_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tl.values = true := by
  decide +kernel
theorem c20tr_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tr.values = true := by
  decide +kernel
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c20tl c20tr (by decide +kernel) c20tl_closed c20tr_closed
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 9065441467
noncomputable def c21tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcb0323c04301cc07f01c0070fc000703c000003c03f3c01
noncomputable def c21tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33cfc30f0f3c3ff0f0c3330cc3e03cb0f2030fcc3
noncomputable def c21t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c21tl c21tr
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c21t⟩
theorem c21tl_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tl.values = true := by
  decide +kernel
theorem c21tr_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tr.values = true := by
  decide +kernel
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c21tl c21tr (by decide +kernel) c21tl_closed c21tr_closed
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 9071841467
noncomputable def c22tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x323c07f010c04c01f00730100040fcc3f003c0003000c0f3001
noncomputable def c22tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cfff0c0cfcf0fcc30f0cfc3c30fc03030f0f230c80f230f8cc3
noncomputable def c22t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c22tl c22tr
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c22t⟩
theorem c22tl_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tl.values = true := by
  decide +kernel
theorem c22tr_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tr.values = true := by
  decide +kernel
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c22tl c22tr (by decide +kernel) c22tl_closed c22tr_closed
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 10307041467
noncomputable def c23t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3cff23cc8cf2030c03230c833c000003c0004332
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c23t⟩
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  decide +kernel
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 11593441467
noncomputable def c24tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3230cb301c0043013c040fcc3f30c000000c000f0001
noncomputable def c24tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf0f0f3c33f0cf03030c303c3c8c0ecc0f0c3
noncomputable def c24t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c24tl c24tr
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c24t⟩
theorem c24tl_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tl.values = true := by
  decide +kernel
theorem c24tr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tr.values = true := by
  decide +kernel
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c24tl c24tr (by decide +kernel) c24tl_closed c24tr_closed
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 11625441467
noncomputable def c25tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x40fcc3f003c00000c0c30303c
noncomputable def c25tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8032c0c8f01f004301cc07f01
noncomputable def c25tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c25tll c25tlr
noncomputable def c25tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33ffc3033f3c3f30c3c33f0f0c3fc0c0c3cc0f0f230f83033c0ccc3
noncomputable def c25t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c25tl c25tr
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c25t⟩
theorem c25tll_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tll.values = true := by
  decide +kernel
theorem c25tlr_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tlr.values = true := by
  decide +kernel
theorem c25tl_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c25tll c25tlr (by decide +kernel) c25tll_closed c25tlr_closed
theorem c25tr_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tr.values = true := by
  decide +kernel
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c25tl c25tr (by decide +kernel) c25tl_closed c25tr_closed
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 20556641467
noncomputable def c26tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0ff3003c00ff0c3c00000003c0c0f00003c
noncomputable def c26tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc83f01cfc070f0100007000103c04cf01
noncomputable def c26tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50172) c26tll c26tlr
noncomputable def c26trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c30cecc338c3f20c0c803f2c0fc8c00e
noncomputable def c26trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03ff3fc3003fccfc33030c0fc3c3f0c3fc3
noncomputable def c26tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196803) c26trl c26trr
noncomputable def c26t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c26tl c26tr
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c26t⟩
theorem c26tll_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tll.values = true := by
  decide +kernel
theorem c26tlr_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tlr.values = true := by
  decide +kernel
theorem c26tl_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50172) c26tll c26tlr (by decide +kernel) c26tll_closed c26tlr_closed
theorem c26trl_closed : every (GhostNGram.checkLocal c26M c26S 2) c26trl.values = true := by
  decide +kernel
theorem c26trr_closed : every (GhostNGram.checkLocal c26M c26S 2) c26trr.values = true := by
  decide +kernel
theorem c26tr_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196803) c26trl c26trr (by decide +kernel) c26trl_closed c26trr_closed
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 2) c26t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c26tl c26tr (by decide +kernel) c26tl_closed c26tr_closed
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 20582241467
noncomputable def c27tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x103c0433fc3cff3f3fc3c0f3f03c0000003c0000f003fc
noncomputable def c27tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fffc3fc00c303f0c00ff0c3f8f0fe0c0cbf03200fcbf0fe
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c27t⟩
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tl.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tr.values = true := by
  decide +kernel
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 2) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 20588641467
noncomputable def c28tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc32000430100c83fc3ff003c00003c003f3ffc
noncomputable def c28tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff030c3c303ffcfe3ffbc3e0fc8c3e33fbffe
noncomputable def c28t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c28tl c28tr
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c28t⟩
theorem c28tl_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tl.values = true := by
  decide +kernel
theorem c28tr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tr.values = true := by
  decide +kernel
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c28tl c28tr (by decide +kernel) c28tl_closed c28tr_closed
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 21830241467
noncomputable def c29t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c80ce030c3c1000003c0004032
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c29t⟩
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  decide +kernel
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 21836641467
noncomputable def c30t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc00e03380c30f04032000003c0004c32
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c30t⟩
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  decide +kernel
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 21839841467
noncomputable def c31t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f03fc00300380ce030c3c100c8001000003c0304c32
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c31t⟩
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  decide +kernel
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 24393441467
noncomputable def c32t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcfc303fc3c3030f0c3cf0cc32c004032c3f000000f00fc0004c0e
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c32t⟩
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  decide +kernel
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 24425441467
noncomputable def c33tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230cb001f00403203f30fc000003cc0f0001
noncomputable def c33tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcfc3ff0c0fff30c3c3030f0c3330f3c3
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c33t⟩
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tl.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tr.values = true := by
  decide +kernel
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 7788641547
noncomputable def c34tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80c100c833c000030000f0001
noncomputable def c34tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c0c3033c03e3cc8cf23fc833e
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c34t⟩
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tl.values = true := by
  decide +kernel
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tr.values = true := by
  decide +kernel
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 7811145207
noncomputable def c35t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf3fc8f3233c80c330c833d00c8001000030000f4332
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c35t⟩
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  decide +kernel
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 9094345207
noncomputable def c36tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd00cb03d3c0403d03f4c010c040010003000c007301
noncomputable def c36tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf0f0f3c33f0c0c3c30f0f230c80f23038cc3
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c36t⟩
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tl.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tr.values = true := by
  decide +kernel
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 10371145207
noncomputable def c37t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3cff23cc8cf2030c03230c803d00000010cf4332
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c37t⟩
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  decide +kernel
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 11654345207
noncomputable def c38t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e0c0c0c300f403200000010304c32
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c38t⟩
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  decide +kernel
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 11670345207
noncomputable def c39t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e0c0c0c300f403200000010304c32
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c39t⟩
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  decide +kernel
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 11686345207
noncomputable def c40t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3033cc3200f8303030403d0000c000004032
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c40t⟩
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  decide +kernel
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 20617545207
noncomputable def c41tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf01c004301cc04fc000003c0cf00001
noncomputable def c41tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc83fdcff40fdc0f433dccf70fd
noncomputable def c41tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c41tll c41tlr
noncomputable def c41trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfce3fc8c0e33383f203cb0f233cb3f2
noncomputable def c41trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffcfc3c30c3c3cf0c0ff
noncomputable def c41tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c41trl c41trr
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c41t⟩
theorem c41tll_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tll.values = true := by
  decide +kernel
theorem c41tlr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tlr.values = true := by
  decide +kernel
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c41tll c41tlr (by decide +kernel) c41tll_closed c41tlr_closed
theorem c41trl_closed : every (GhostNGram.checkLocal c41M c41S 1) c41trl.values = true := by
  decide +kernel
theorem c41trr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41trr.values = true := by
  decide +kernel
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c41trl c41trr (by decide +kernel) c41trl_closed c41trr_closed
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 20620745207
noncomputable def c42tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f4301cc04f013f0000100003c0cf03001
noncomputable def c42tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cb03230c80f20ff73fdccf40fdc3f4032
noncomputable def c42tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c42tll c42tlr
noncomputable def c42trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cecf380cec338cce003b00e0fcb3f23fc8c0e
noncomputable def c42trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff0f0f3c3030f0c3330cfc3
noncomputable def c42tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c42trl c42trr
noncomputable def c42t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c42tl c42tr
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c42t⟩
theorem c42tll_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tll.values = true := by
  decide +kernel
theorem c42tlr_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tlr.values = true := by
  decide +kernel
theorem c42tl_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c42tll c42tlr (by decide +kernel) c42tll_closed c42tlr_closed
theorem c42trl_closed : every (GhostNGram.checkLocal c42M c42S 1) c42trl.values = true := by
  decide +kernel
theorem c42trr_closed : every (GhostNGram.checkLocal c42M c42S 1) c42trr.values = true := by
  decide +kernel
theorem c42tr_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c42trl c42trr (by decide +kernel) c42trl_closed c42trr_closed
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c42tl c42tr (by decide +kernel) c42tl_closed c42tr_closed
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 20623945207
noncomputable def c43tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330100070010c073c00000cc00f00fc0
noncomputable def c43tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc320ff73fd00c80fd00f433dccf70fd
noncomputable def c43tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c43tll c43tlr
noncomputable def c43trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30033038cce3f3b3f2c3c8cf20fc8ff2
noncomputable def c43trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffcfc3c30c3c3cf0f03f
noncomputable def c43tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c43trl c43trr
noncomputable def c43t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c43tl c43tr
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c43t⟩
theorem c43tll_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tll.values = true := by
  decide +kernel
theorem c43tlr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tlr.values = true := by
  decide +kernel
theorem c43tl_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c43tll c43tlr (by decide +kernel) c43tll_closed c43tlr_closed
theorem c43trl_closed : every (GhostNGram.checkLocal c43M c43S 1) c43trl.values = true := by
  decide +kernel
theorem c43trr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43trr.values = true := by
  decide +kernel
theorem c43tr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c43trl c43trr (by decide +kernel) c43trl_closed c43trr_closed
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c43tl c43tr (by decide +kernel) c43tl_closed c43tr_closed
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 21910345207
noncomputable def c44tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c833d00c83c10000300000403d
noncomputable def c44tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc0c303fc0ce3cc8cf23fc83ce
noncomputable def c44t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c44tl c44tr
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c44t⟩
theorem c44tl_closed : every (GhostNGram.checkLocal c44M c44S 1) c44tl.values = true := by
  decide +kernel
theorem c44tr_closed : every (GhostNGram.checkLocal c44M c44S 1) c44tr.values = true := by
  decide +kernel
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c44tl c44tr (by decide +kernel) c44tl_closed c44tr_closed
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 24454345207
noncomputable def c45tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb03d03f70fdc004c010003000000403d
noncomputable def c45tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff3c33f0c0ffc30ccc330c8c0e030c3c3
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c45t⟩
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tl.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tr.values = true := by
  decide +kernel
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 7852777207
noncomputable def c46tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c833d00c80c10000300000403d
noncomputable def c46tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c0c3033c03e3cc8cf23fc833e
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c46t⟩
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tl.values = true := by
  decide +kernel
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tr.values = true := by
  decide +kernel
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 7910345207
noncomputable def c47tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc800100f433d3c00cc00000c000c00fc0
noncomputable def c47tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0cf80c3033cff20cc8f3233c803e
noncomputable def c47t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c47tl c47tr
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c47t⟩
theorem c47tl_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tl.values = true := by
  decide +kernel
theorem c47tr_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tr.values = true := by
  decide +kernel
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c47tl c47tr (by decide +kernel) c47tl_closed c47tr_closed
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 10470345207
noncomputable def c48tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32000403d0cf4cc00000c003c00fc0
noncomputable def c48tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0cf80c3033cff20cc8f3233c803e
noncomputable def c48t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c48tl c48tr
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c48t⟩
theorem c48tl_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tl.values = true := by
  decide +kernel
theorem c48tr_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tr.values = true := by
  decide +kernel
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c48tl c48tr (by decide +kernel) c48tl_closed c48tr_closed
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 230369287
noncomputable def c49tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf403dc0f7301c0043013c04f0c3300c0c03000003000f00c300001
noncomputable def c49tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c3030f003cc0f0c303f803e0cf80f200c8332c3cb0fe
noncomputable def c49t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c49tl c49tr
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c49t⟩
theorem c49tl_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tl.values = true := by
  decide +kernel
theorem c49tr_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tr.values = true := by
  decide +kernel
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c49tl c49tr (by decide +kernel) c49tl_closed c49tr_closed
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 230385247
noncomputable def c50tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf2c03c80032000f7003dc00c80001c0004300c000003000cc030c001
noncomputable def c50tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c3ccf0f03c33030c03c330f0cc0fe0030c00fe000fb003ec03fb00c3
noncomputable def c50t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c50tl c50tr
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c50t⟩
theorem c50tl_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tl.values = true := by
  decide +kernel
theorem c50tr_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tr.values = true := by
  decide +kernel
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 2) c50t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c50tl c50tr (by decide +kernel) c50tl_closed c50tr_closed
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 230385287
noncomputable def c51tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f2303cb0032c00f40032003c80001c0004300c000003000cc030003d
noncomputable def c51tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c3ccf0f03c33030c03c330f0cc0030030f00fec00f800fe303fb00c3
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c51t⟩
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tl.values = true := by
  decide +kernel
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tr.values = true := by
  decide +kernel
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 2) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 230385427
noncomputable def c52t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc30f0c03e00c80f203f800100f7c000000c0030f0c3d
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c52t⟩
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  decide +kernel
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 2796769207
noncomputable def c53tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3d0ff00000100c040cc00000000c00c30033c0
noncomputable def c53tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c8cffd000c8ccfd00cf40f3d303f4c3fd
noncomputable def c53tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c53tll c53tlr
noncomputable def c53trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333e3ffc8003e0c0f8fcf2003c8f0f2033c8f3f2
noncomputable def c53trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c30cf0cf3c03c3003f80cfe0030c00cf
noncomputable def c53tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16190) c53trl c53trr
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c53t⟩
theorem c53tll_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tll.values = true := by
  decide +kernel
theorem c53tlr_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tlr.values = true := by
  decide +kernel
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c53tll c53tlr (by decide +kernel) c53tll_closed c53tlr_closed
theorem c53trl_closed : every (GhostNGram.checkLocal c53M c53S 2) c53trl.values = true := by
  decide +kernel
theorem c53trr_closed : every (GhostNGram.checkLocal c53M c53S 2) c53trr.values = true := by
  decide +kernel
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16190) c53trl c53trr (by decide +kernel) c53trl_closed c53trr_closed
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 2) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 7916641207
noncomputable def c54t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0cf8ff200f80c33cc8c320cc8001000030000c8cf2
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c54t⟩
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  decide +kernel
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 9196689207
noncomputable def c55tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03203c3400320c0c80301000000c0000004030d
noncomputable def c55tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf23fcc800f23c3c8f3320f0c8fc320ccc83f32
noncomputable def c55tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c55tll c55tlr
noncomputable def c55trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfe0f0f8333e0fcf8303e3cfc8fff2000f80c3e
noncomputable def c55trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c3ccf0cf3c30cf0030c03c30033c0ccf
noncomputable def c55tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3326) c55trl c55trr
noncomputable def c55t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c55tl c55tr
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c55t⟩
theorem c55tll_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tll.values = true := by
  decide +kernel
theorem c55tlr_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tlr.values = true := by
  decide +kernel
theorem c55tl_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c55tll c55tlr (by decide +kernel) c55tll_closed c55tlr_closed
theorem c55trl_closed : every (GhostNGram.checkLocal c55M c55S 2) c55trl.values = true := by
  decide +kernel
theorem c55trr_closed : every (GhostNGram.checkLocal c55M c55S 2) c55trr.values = true := by
  decide +kernel
theorem c55tr_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3326) c55trl c55trr (by decide +kernel) c55trl_closed c55trr_closed
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 2) c55t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c55tl c55tr (by decide +kernel) c55tl_closed c55tr_closed
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 9196769207
noncomputable def c56tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf23f3c800f20c0c8f0323c3c8033d03cf40001000000cc000c040032
noncomputable def c56tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf0ff3c00cf0030c03c30c33c3f3e003f8303e3ffc8003e0ccf80cfe
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c56t⟩
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tl.values = true := by
  decide +kernel
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tr.values = true := by
  decide +kernel
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 2) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 14316641527
noncomputable def c57tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3200c8c320004ffcfff0301f3f00fc33f0c3c00003c0f0f03fc
noncomputable def c57tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff030cffefff83c3f3f80fe33f8c3e0fc803ef0f83fe
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c57t⟩
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tl.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tr.values = true := by
  decide +kernel
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 20716641227
noncomputable def c58tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x13033033ccccf30c3c00000003c0c0f03000c
noncomputable def c58tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f2000c83032fc0c83f0103c070f0133c073f01
noncomputable def c58tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196609) c58tll c58tlr
noncomputable def c58trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc300ffb03fe30ff830fe30fc8003e3c0fb30fe
noncomputable def c58trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3fc00ffc03fc3fc303f0f0fc333f0f3fc3
noncomputable def c58tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196803) c58trl c58trr
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c58t⟩
theorem c58tll_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tll.values = true := by
  decide +kernel
theorem c58tlr_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tlr.values = true := by
  decide +kernel
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196609) c58tll c58tlr (by decide +kernel) c58tll_closed c58tlr_closed
theorem c58trl_closed : every (GhostNGram.checkLocal c58M c58S 2) c58trl.values = true := by
  decide +kernel
theorem c58trr_closed : every (GhostNGram.checkLocal c58M c58S 2) c58trr.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196803) c58trl c58trr (by decide +kernel) c58trl_closed c58trr_closed
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 2) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 20716641267
noncomputable def c59tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x1c0004c3cc0cf3333cc30f0003cc0000003c0c0f0303cc
noncomputable def c59tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f230fc8f032fc0c803f2cfc040032c3c04cf010fc043032
noncomputable def c59tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3841) c59tll c59tlr
noncomputable def c59trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303fe30ff830fecc3f803fe003fb00fe0c0fb303e3c0f8c0fe
noncomputable def c59trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330ff3c3fc00ffc03fc30ff33f0c3fc3c030c0fc3c3f0f3fc3
noncomputable def c59tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 195) c59trl c59trr
noncomputable def c59t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c59tl c59tr
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c59t⟩
theorem c59tll_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tll.values = true := by
  decide +kernel
theorem c59tlr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tlr.values = true := by
  decide +kernel
theorem c59tl_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3841) c59tll c59tlr (by decide +kernel) c59tll_closed c59tlr_closed
theorem c59trl_closed : every (GhostNGram.checkLocal c59M c59S 2) c59trl.values = true := by
  decide +kernel
theorem c59trr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59trr.values = true := by
  decide +kernel
theorem c59tr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 195) c59trl c59trr (by decide +kernel) c59trl_closed c59trr_closed
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 2) c59t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c59tl c59tr (by decide +kernel) c59tl_closed c59tr_closed
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 20716641327
noncomputable def c60tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3f3030c3c33f0c0030c0c00003000f03c0c
noncomputable def c60tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3c8f32fcc80f230cbc32000430100c8332
noncomputable def c60tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c60tll c60tlr
noncomputable def c60trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef3f8f3efcf80fe30fbc3e3fcbff200f833e
noncomputable def c60trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0f0c0ff3ffbffe030ccff
noncomputable def c60tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c60trl c60trr
noncomputable def c60t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c60tl c60tr
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c60t⟩
theorem c60tll_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tll.values = true := by
  decide +kernel
theorem c60tlr_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tlr.values = true := by
  decide +kernel
theorem c60tl_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c60tll c60tlr (by decide +kernel) c60tll_closed c60tlr_closed
theorem c60trl_closed : every (GhostNGram.checkLocal c60M c60S 1) c60trl.values = true := by
  decide +kernel
theorem c60trr_closed : every (GhostNGram.checkLocal c60M c60S 1) c60trr.values = true := by
  decide +kernel
theorem c60tr_closed : every (GhostNGram.checkLocal c60M c60S 1) c60tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c60trl c60trr (by decide +kernel) c60trl_closed c60trr_closed
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c60tl c60tr (by decide +kernel) c60tl_closed c60tr_closed
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 20716641367
noncomputable def c61tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32000430100c8fcc00003c00f33fcc
noncomputable def c61tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff2f3c83f23fc80f20cc8f32fcc8cf2
noncomputable def c61tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c61tll c61tlr
noncomputable def c61trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe03f8cfef3f8f3e30fbc3e0cfbf3e
noncomputable def c61trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fffff80c30f0ccff
noncomputable def c61tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c61trl c61trr
noncomputable def c61t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c61tl c61tr
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c61t⟩
theorem c61tll_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tll.values = true := by
  decide +kernel
theorem c61tlr_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tlr.values = true := by
  decide +kernel
theorem c61tl_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c61tll c61tlr (by decide +kernel) c61tll_closed c61tlr_closed
theorem c61trl_closed : every (GhostNGram.checkLocal c61M c61S 1) c61trl.values = true := by
  decide +kernel
theorem c61trr_closed : every (GhostNGram.checkLocal c61M c61S 1) c61trr.values = true := by
  decide +kernel
theorem c61tr_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c61trl c61trr (by decide +kernel) c61trl_closed c61trr_closed
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c61tl c61tr (by decide +kernel) c61tl_closed c61tr_closed
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 20716641387
noncomputable def c62tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x10c043cc3f33fcc0330ccc00000c00f03ccc
noncomputable def c62tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2ffc8cf2f3c83f23ccbf3230cbc320cc80f2
noncomputable def c62tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c62tll c62tlr
noncomputable def c62trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffefff8cfef3f83fe3cfbf3e30fbc3e0cf80fe
noncomputable def c62trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3cfff3f030c3c30cfc0ff
noncomputable def c62tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c62trl c62trr
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c62t⟩
theorem c62tll_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tll.values = true := by
  decide +kernel
theorem c62tlr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tlr.values = true := by
  decide +kernel
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c62tll c62tlr (by decide +kernel) c62tll_closed c62tlr_closed
theorem c62trl_closed : every (GhostNGram.checkLocal c62M c62S 1) c62trl.values = true := by
  decide +kernel
theorem c62trr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62trr.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c62trl c62trr (by decide +kernel) c62trl_closed c62trr_closed
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 20716641467
noncomputable def c63tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f200fbc3200c8c3203cbffc00043fc00003c03ff0301
noncomputable def c63tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff030c3c303fc3fe3ff8cfef0f80fef3fbffe
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c63t⟩
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tl.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tr.values = true := by
  decide +kernel
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 20716641487
noncomputable def c64tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf8c3e03c8c32f0c83f20c07ffc00043fc00003c03ff0032
noncomputable def c64tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff0f0c0fff3fcffefffbcfe03f8cfe0ff80c3
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c64t⟩
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tl.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tr.values = true := by
  decide +kernel
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 20716641527
noncomputable def c65tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f200fbc3200c8c3203cbffc00043fc00003c03ff0301
noncomputable def c65tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff030c3c303fc3fe3ff8cfef0f80fef3fbffe
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c65t⟩
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tl.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tr.values = true := by
  decide +kernel
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 20716641567
noncomputable def c66tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f200fbc3200c8c3203cbffc00043fc00003c03ff0301
noncomputable def c66tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff030c3c303fc3fe3ff8cfef0f80fef3fbffe
noncomputable def c66t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c66tl c66tr
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c66t⟩
theorem c66tl_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tl.values = true := by
  decide +kernel
theorem c66tr_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tr.values = true := by
  decide +kernel
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c66tl c66tr (by decide +kernel) c66tl_closed c66tr_closed
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 20716641587
noncomputable def c67tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf8c3e03c8c32f0c83f20c07ffc00043fc00003c03ff0032
noncomputable def c67tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff030cffefffbcfe03f8cfe0ff83c3
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c67t⟩
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tl.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tr.values = true := by
  decide +kernel
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 14339169247
noncomputable def c68tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x4300ccc03300c000000300000300c0c0
noncomputable def c68tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00f73301000f4c301300040301c0c043301
noncomputable def c68tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196609) c68tll c68tlr
noncomputable def c68trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f00c33030cc0f2c00c800f2c03c800c3
noncomputable def c68trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303fc00ffc03fc003f30f0c33c3ccf0f003f
noncomputable def c68tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197571) c68trl c68trr
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c68t⟩
theorem c68tll_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tll.values = true := by
  decide +kernel
theorem c68tlr_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tlr.values = true := by
  decide +kernel
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196609) c68tll c68tlr (by decide +kernel) c68tll_closed c68tlr_closed
theorem c68trl_closed : every (GhostNGram.checkLocal c68M c68S 2) c68trl.values = true := by
  decide +kernel
theorem c68trr_closed : every (GhostNGram.checkLocal c68M c68S 2) c68trr.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197571) c68trl c68trr (by decide +kernel) c68trl_closed c68trr_closed
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 2) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 14339169267
noncomputable def c69tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c30cc030300c00000c003c030c0
noncomputable def c69tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf703d0cf4f01c004301cc0403d
noncomputable def c69tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c69tll c69tlr
noncomputable def c69trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c0c3c30c0f2c0c8332cccb0f2
noncomputable def c69trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff33f03ff03fcf0cfc300fc33f
noncomputable def c69tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c69trl c69trr
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c69t⟩
theorem c69tll_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tll.values = true := by
  decide +kernel
theorem c69tlr_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tlr.values = true := by
  decide +kernel
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c69tll c69tlr (by decide +kernel) c69tll_closed c69tlr_closed
theorem c69trl_closed : every (GhostNGram.checkLocal c69M c69S 1) c69trl.values = true := by
  decide +kernel
theorem c69trr_closed : every (GhostNGram.checkLocal c69M c69S 1) c69trr.values = true := by
  decide +kernel
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c69trl c69trr (by decide +kernel) c69trl_closed c69trr_closed
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 14339169447
noncomputable def c70tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x301000f40cfc00004f00100300f0c0000003000cc000303c
noncomputable def c70tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc03c3000ffc03f003c800c30ccf40032f00c8f0c3
noncomputable def c70t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c70tl c70tr
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c70t⟩
theorem c70tl_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tl.values = true := by
  decide +kernel
theorem c70tr_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tr.values = true := by
  decide +kernel
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 2) c70t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c70tl c70tr (by decide +kernel) c70tl_closed c70tr_closed
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 14339169467
noncomputable def c71tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40010c04c3c0000c000303c3c
noncomputable def c71tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fc3c3f0c80f2030c03f
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c71t⟩
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tl.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tr.values = true := by
  decide +kernel
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 14377577207
noncomputable def c72tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d03070c133070010000c000004c01
noncomputable def c72tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fc30ccc300ff03e00cb03200f80c3
noncomputable def c72t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c72tl c72tr
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c72t⟩
theorem c72tl_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tl.values = true := by
  decide +kernel
theorem c72tr_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tr.values = true := by
  decide +kernel
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c72tl c72tr (by decide +kernel) c72tl_closed c72tr_closed
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 14339185227
noncomputable def c73tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c80f2c0f4c0100f40320004c0c3330c000003000c033001
noncomputable def c73tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ff00ff03fc3fc3c3cf0f0c333c80c3330cfc3
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c73t⟩
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tl.values = true := by
  decide +kernel
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tr.values = true := by
  decide +kernel
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 14339185247
noncomputable def c74tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3c803dc0f403233300010000c003033001
noncomputable def c74tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffcf0cfc3030f0c30f0c03f
noncomputable def c74t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c74tl c74tr
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c74t⟩
theorem c74tl_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tl.values = true := by
  decide +kernel
theorem c74tr_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tr.values = true := by
  decide +kernel
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c74tl c74tr (by decide +kernel) c74tl_closed c74tr_closed
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 14339185287
noncomputable def c75tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c8cf2c0f403203c8001c004c0c0000c00333003d
noncomputable def c75tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0fc0ffc3ff3c33f0f0c3c00c0c30f0c03f
noncomputable def c75t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c75tl c75tr
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c75t⟩
theorem c75tl_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tl.values = true := by
  decide +kernel
theorem c75tr_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tr.values = true := by
  decide +kernel
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c75tl c75tr (by decide +kernel) c75tl_closed c75tr_closed
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 14339185467
noncomputable def c76t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff0f0c0f2030c03f00c800100f4c3c0000c00f0f3c32
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c76t⟩
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  decide +kernel
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 14339185487
noncomputable def c77tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0f20000c00f2c00f40032c03c80001c0004303c000003000cc0f0003d
noncomputable def c77tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03ffc0ff3cf0c003f003fc03c3c0f0c00c3f000cf003c030fc3c3
noncomputable def c77t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c77tl c77tr
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fcc00), c77t⟩
theorem c77tl_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tl.values = true := by
  decide +kernel
theorem c77tr_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tr.values = true := by
  decide +kernel
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 2) c77t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c77tl c77tr (by decide +kernel) c77tl_closed c77tr_closed
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 1987105287
noncomputable def c78tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb032c00400dc034c0cf03000c0000c00c030001
noncomputable def c78tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fcf3033f0cf03cf0f3f0c8033c0cccf3
noncomputable def c78t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c78tl c78tr
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c78t⟩
theorem c78tl_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tl.values = true := by
  decide +kernel
theorem c78tr_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tr.values = true := by
  decide +kernel
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c78tl c78tr (by decide +kernel) c78tl_closed c78tr_closed
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 3267105287
noncomputable def c79tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c800dc034032f0300010000c003033001
noncomputable def c79tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccfc3cccf3f0cb03303cfcf3
noncomputable def c79t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c79tl c79tr
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c79t⟩
theorem c79tl_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tl.values = true := by
  decide +kernel
theorem c79tr_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tr.values = true := by
  decide +kernel
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c79tl c79tr (by decide +kernel) c79tl_closed c79tr_closed
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 5827105287
noncomputable def c80tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc32c034032c0c8001c004c0c0000c00f03000d
noncomputable def c80tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00f033f0cf33cfcf3c0cc0f3c3cc00f
noncomputable def c80t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c80tl c80tr
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c80t⟩
theorem c80tl_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tl.values = true := by
  decide +kernel
theorem c80tr_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tr.values = true := by
  decide +kernel
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c80tl c80tr (by decide +kernel) c80tl_closed c80tr_closed
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 8387105287
noncomputable def c81tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30340c0130034330c0f0333c0c00004300cccc0330c000c000000cc0033c000cc03300c
noncomputable def c81tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3033c0cf30033c00f3330ccc333303cc03320f0cb3c32cc0c8c30d000c83032030c8c033
noncomputable def c81t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c81tl c81tr
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0xcc3300), c81t⟩
theorem c81tl_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tl.values = true := by
  decide +kernel
theorem c81tr_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tr.values = true := by
  decide +kernel
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 2) c81t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c81tl c81tr (by decide +kernel) c81tl_closed c81tr_closed
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 9667105287
noncomputable def c82tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc330f00c0f030fc0cccc0330c0000033000cf000300c
noncomputable def c82tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc8030d30c37c30df0034cc0d0c004030130037cc0d
noncomputable def c82tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c82tll c82tlr
noncomputable def c82trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330cc00f2300cfc033330c83c320c0c8f032030c8fc32
noncomputable def c82trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cf3003ccc0f0033c30f330ccfc333003cc03f3
noncomputable def c82tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248883) c82trl c82trr
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 5 3 2 0xf0fc300), c82t⟩
theorem c82tll_closed : every (GhostNGram.checkLocal c82M c82S 2) c82tll.values = true := by
  decide +kernel
theorem c82tlr_closed : every (GhostNGram.checkLocal c82M c82S 2) c82tlr.values = true := by
  decide +kernel
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 2) c82tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c82tll c82tlr (by decide +kernel) c82tll_closed c82tlr_closed
theorem c82trl_closed : every (GhostNGram.checkLocal c82M c82S 2) c82trl.values = true := by
  decide +kernel
theorem c82trr_closed : every (GhostNGram.checkLocal c82M c82S 2) c82trr.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 2) c82tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248883) c82trl c82trr (by decide +kernel) c82trl_closed c82trr_closed
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 2) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 10947105287
noncomputable def c83tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3032cc0c80001300340032cc030330c0000330000c033330c
noncomputable def c83tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf3333cccf30033cc0cf003ccc0f30cccb3332300cc0cf3
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c83t⟩
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tl.values = true := by
  decide +kernel
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tr.values = true := by
  decide +kernel
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 2) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 12227105287
noncomputable def c84tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00d33034300c0f0300001ccc0030c0000033000cf00330c0
noncomputable def c84tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30033ccc3300cccc333030c83c3230c3400320c0c8c033
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c84t⟩
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tl.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tr.values = true := by
  decide +kernel
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 2) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 14787105287
noncomputable def c85tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c800dc034032f0300010000c003033001
noncomputable def c85tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0ffc3fccffc3cccf3f0cb03303cfcf3
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c85t⟩
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tl.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tr.values = true := by
  decide +kernel
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 21187105287
noncomputable def c86tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30034cc0d000043c0c0cf300f01ccf0003c00cf033c00000033000cfc00300c
noncomputable def c86tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff303fc00f3330cccf3303fcc3c3200fc8303233c340032030c8c033
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c86t⟩
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tl.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tr.values = true := by
  decide +kernel
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 2) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 23747105287
noncomputable def c87tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc8c00d000c830320cf303fcc0000330000c0300001
noncomputable def c87tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffcc0ff30ffc0fff003cc0ff303fc83ff2300cc00ff
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c87t⟩
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tl.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tr.values = true := by
  decide +kernel
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 2) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 25027105287
noncomputable def c88tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff33ccc3f33c0c0000c003030ccc
noncomputable def c88tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc32f0c8032c00400dc037032
noncomputable def c88tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c88tll c88tlr
noncomputable def c88tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffc3fccff0fff03f3fcfff30fcf0f333cfcf3cfcc0ff
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c88t⟩
theorem c88tll_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tll.values = true := by
  decide +kernel
theorem c88tlr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tlr.values = true := by
  decide +kernel
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c88tll c88tlr (by decide +kernel) c88tll_closed c88tlr_closed
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tr.values = true := by
  decide +kernel
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 10947113287
noncomputable def c89t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc000f000c8c0330c0cc000130034f0000000330000c030300d
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c89t⟩
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 2) c89t.values = true := by
  decide +kernel
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 23747113287
noncomputable def c90tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c833f2000c8c00d0c03400f20ff3030cc0cf30f0000000330000c0300001
noncomputable def c90tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff33ffc03ff300fcc0ff30ffc03f303fcc30330ffc8c033003cc003f
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c90t⟩
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tl.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tr.values = true := by
  decide +kernel
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 2) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 10947145287
noncomputable def c91tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0c80001300f40032cc030330c0000330000c033330c
noncomputable def c91tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3333cccf33033c0ccf003ccc0f30cccb3332300cc0cf3
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c91t⟩
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tl.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tr.values = true := by
  decide +kernel
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 2) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 23747145287
noncomputable def c92tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303200004c03d000c833cc0000330000c0303fcc
noncomputable def c92tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff303fcc3ff03ffc00f303fc83ff2300cc0ff3
noncomputable def c92t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c92tl c92tr
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c92t⟩
theorem c92tl_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tl.values = true := by
  decide +kernel
theorem c92tr_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tr.values = true := by
  decide +kernel
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 2) c92t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c92tl c92tr (by decide +kernel) c92tl_closed c92tr_closed
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 4547169287
noncomputable def c93tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333cc03030f0c03030c00000c003c00cc0
noncomputable def c93tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dcc04f01fc070013333ccc0004301
noncomputable def c93tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c93tll c93tlr
noncomputable def c93trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccc0f2c3cb033fcf40320cf733d3cf4332
noncomputable def c93trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f003f00f0c3cff3c3cc3f3cfcfff3
noncomputable def c93tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c93trl c93trr
noncomputable def c93t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c93tl c93tr
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c93t⟩
theorem c93tll_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tll.values = true := by
  decide +kernel
theorem c93tlr_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tlr.values = true := by
  decide +kernel
theorem c93tl_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c93tll c93tlr (by decide +kernel) c93tll_closed c93tlr_closed
theorem c93trl_closed : every (GhostNGram.checkLocal c93M c93S 1) c93trl.values = true := by
  decide +kernel
theorem c93trr_closed : every (GhostNGram.checkLocal c93M c93S 1) c93trr.values = true := by
  decide +kernel
theorem c93tr_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c93trl c93trr (by decide +kernel) c93trl_closed c93trr_closed
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c93tl c93tr (by decide +kernel) c93tl_closed c93tr_closed
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 10947169287
noncomputable def c94tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0303c0c0f3033cc00c03030c0cc3033c00000033000ccc000cc0
noncomputable def c94tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc33d000c8c03d330f4033d0f33000010cc33330c0c3300301
noncomputable def c94tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211980) c94tll c94tlr
noncomputable def c94trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330ccc333003c80cf2300cc03320ccc83c32cc0c80c32cf0cb3332
noncomputable def c94trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf3333cc30f0033cc0cf00fccc00f303cc0cf3333cccc0f
noncomputable def c94tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c94trl c94trr
noncomputable def c94t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c94tl c94tr
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c94t⟩
theorem c94tll_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tll.values = true := by
  decide +kernel
theorem c94tlr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tlr.values = true := by
  decide +kernel
theorem c94tl_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211980) c94tll c94tlr (by decide +kernel) c94tll_closed c94tlr_closed
theorem c94trl_closed : every (GhostNGram.checkLocal c94M c94S 2) c94trl.values = true := by
  decide +kernel
theorem c94trr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94trr.values = true := by
  decide +kernel
theorem c94tr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c94trl c94trr (by decide +kernel) c94trl_closed c94trr_closed
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 2) c94t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c94tl c94tr (by decide +kernel) c94tl_closed c94tr_closed
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 23747169287
noncomputable def c95tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3c80032003c8c03d00004030100cf433cc0c3303ccc033000000cc00030c00c0303fcc
noncomputable def c95tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ffcc3ff03ffcccff30cfcc0ff00ffc0ff3003cc03f30ffc83cf20cfc80ff2300ccc03f
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c95t⟩
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tl.values = true := by
  decide +kernel
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tr.values = true := by
  decide +kernel
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 2) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 710377287
noncomputable def c96t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303cc00ec0f4032c038cc103070c100040003000c0cc00403d
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c96t⟩
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  decide +kernel
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 713577287
noncomputable def c97t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303cc00ec0f4032c038cc103070c100040003000c0cc00403d
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c97t⟩
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  decide +kernel
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 716777287
noncomputable def c98t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303cc00ec0f4032c038cc103070c100040003000c0cc00403d
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c98t⟩
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  decide +kernel
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 719977287
noncomputable def c99tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33040c1c3040010000c003033001
noncomputable def c99tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cf00ec0f40320038033
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c99t⟩
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tl.values = true := by
  decide +kernel
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tr.values = true := by
  decide +kernel
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 726377287
noncomputable def c100t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300cc00f300038c03d000c8c00e0c30400010030730000000030000c030003d
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c100t⟩
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 2) c100t.values = true := by
  decide +kernel
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 729577287
noncomputable def c101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c13304c01f0040c1f0300010000c003033001
noncomputable def c101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cf03303cf0f3c0c800e00f703d00cb00e
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c101t⟩
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tl.values = true := by
  decide +kernel
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tr.values = true := by
  decide +kernel
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 742377287
noncomputable def c102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303cc03ec0f4032c0f8cc103070c100040003000c0cc00403d
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c102t⟩
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  decide +kernel
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 745577287
noncomputable def c103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc1f304c0103070c1f0300010000c003033001
noncomputable def c103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3cccf300fb03ec0f4032c0cb033
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c103t⟩
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tl.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tr.values = true := by
  decide +kernel
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 767977287
noncomputable def c104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3040c1c304cc1f0300010000c003033001
noncomputable def c104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf303cf0f333cf03ec0f403200fb033
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c104t⟩
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tl.values = true := by
  decide +kernel
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tr.values = true := by
  decide +kernel
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 1987185287
noncomputable def c105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cb0f2c0f700100f4032f3330cc3330c0c0000c000330001
noncomputable def c105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3c00fc03f3cf3fcc3f3cfcc0f3f3cb033c3cfff3
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c105t⟩
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tl.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tr.values = true := by
  decide +kernel
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 3267185287
noncomputable def c106tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30013f33fcc0004ccc0000c003033ccc
noncomputable def c106tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c803203c83fdc0f40fdc3f73fd
noncomputable def c106tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c106tll c106tlr
noncomputable def c106trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c0cc0f3c3ccff2f3c83f2cfcbff2
noncomputable def c106trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cf3fcfff3c03c3cf
noncomputable def c106tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c106trl c106trr
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c106t⟩
theorem c106tll_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tll.values = true := by
  decide +kernel
theorem c106tlr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tlr.values = true := by
  decide +kernel
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c106tll c106tlr (by decide +kernel) c106tll_closed c106tlr_closed
theorem c106trl_closed : every (GhostNGram.checkLocal c106M c106S 1) c106trl.values = true := by
  decide +kernel
theorem c106trr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106trr.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c106trl c106trr (by decide +kernel) c106trl_closed c106trr_closed
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 5827185287
noncomputable def c107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3333cbcf203cb03d00cb0f2c007ccc0004c0c0000c00333003d
noncomputable def c107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3c0cfc33f3cf003cff3ffcc3f303cf0f3cfcf00f
noncomputable def c107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c107tl c107tr
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c107t⟩
theorem c107tl_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tl.values = true := by
  decide +kernel
theorem c107tr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tr.values = true := by
  decide +kernel
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c107tl c107tr (by decide +kernel) c107tl_closed c107tr_closed
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 8387185287
noncomputable def c108tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0303f00cfc0333c00f0033c00000003000cc0000f00
noncomputable def c108tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f40c01000f4c03d0f3333ccc0fc3030cccc3300001
noncomputable def c108tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15372) c108tll c108tlr
noncomputable def c108trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300cf30f20f3cb3cf203cc800f233cf40032030c830f2
noncomputable def c108trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f3ccc0f33c3c03cf00fccc3f333ccc00f3033ccc00f
noncomputable def c108tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52275) c108trl c108trr
noncomputable def c108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52285) c108tl c108tr
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 4 3 2 0xcc3300), c108t⟩
theorem c108tll_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tll.values = true := by
  decide +kernel
theorem c108tlr_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tlr.values = true := by
  decide +kernel
theorem c108tl_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15372) c108tll c108tlr (by decide +kernel) c108tll_closed c108tlr_closed
theorem c108trl_closed : every (GhostNGram.checkLocal c108M c108S 2) c108trl.values = true := by
  decide +kernel
theorem c108trr_closed : every (GhostNGram.checkLocal c108M c108S 2) c108trr.values = true := by
  decide +kernel
theorem c108tr_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52275) c108trl c108trr (by decide +kernel) c108trl_closed c108trr_closed
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 2) c108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52285) c108tl c108tr (by decide +kernel) c108tl_closed c108tr_closed
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 10947185287
noncomputable def c109tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc33330c0f030300ccc0333c0ccf3033f00cc3033c00000033000ccc0333c0
noncomputable def c109tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0cb3c32cc0c800320c0c80c3230cf4c03d330f73ccccfc3330cc00004cf3d
noncomputable def c109tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16140) c109tll c109tlr
noncomputable def c109trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33ccc00f3330cf3cf2300ccc333cc3cb3f320c3c80f320cccb33320fcc83cf2
noncomputable def c109trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf30f3c0ccf0033cc0cf3333ccc0f30c3cc3f3033ccccf33003ccf0f
noncomputable def c109tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c109trl c109trr
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c109t⟩
theorem c109tll_closed : every (GhostNGram.checkLocal c109M c109S 2) c109tll.values = true := by
  decide +kernel
theorem c109tlr_closed : every (GhostNGram.checkLocal c109M c109S 2) c109tlr.values = true := by
  decide +kernel
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 2) c109tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16140) c109tll c109tlr (by decide +kernel) c109tll_closed c109tlr_closed
theorem c109trl_closed : every (GhostNGram.checkLocal c109M c109S 2) c109trl.values = true := by
  decide +kernel
theorem c109trr_closed : every (GhostNGram.checkLocal c109M c109S 2) c109trr.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 2) c109tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c109trl c109trr (by decide +kernel) c109trl_closed c109trr_closed
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 2) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 14787185287
noncomputable def c110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f233c803200f703d03cbccc0004c0c0000c003333001
noncomputable def c110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffffc0fc3ffcfff3f33fcf0f3c0cc0f30fcfff3
noncomputable def c110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c110tl c110tr
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c110t⟩
theorem c110tl_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tl.values = true := by
  decide +kernel
theorem c110tr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tr.values = true := by
  decide +kernel
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c110tl c110tr (by decide +kernel) c110tl_closed c110tr_closed
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 21187185287
noncomputable def c111tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0300fc00ff003cc00000330000c30033c0
noncomputable def c111tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf4c03d00cf400010f33033cc0ff300f01
noncomputable def c111tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c111tll c111tlr
noncomputable def c111tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ffc03ff30ffcc0ff30cfccf3f333fc0ff3003cc03f303fc830f2033c803f2300ccc03f
noncomputable def c111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c111tl c111tr
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c111t⟩
theorem c111tll_closed : every (GhostNGram.checkLocal c111M c111S 2) c111tll.values = true := by
  decide +kernel
theorem c111tlr_closed : every (GhostNGram.checkLocal c111M c111S 2) c111tlr.values = true := by
  decide +kernel
theorem c111tl_closed : every (GhostNGram.checkLocal c111M c111S 2) c111tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c111tll c111tlr (by decide +kernel) c111tll_closed c111tlr_closed
theorem c111tr_closed : every (GhostNGram.checkLocal c111M c111S 2) c111tr.values = true := by
  decide +kernel
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 2) c111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c111tl c111tr (by decide +kernel) c111tl_closed c111tr_closed
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 23747185287
noncomputable def c112tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc8c03d000c830f20cf303fcc0000330000c0300001
noncomputable def c112tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff00ffcc3ff03ffc0ff30ffc8c033003ccc0ff
noncomputable def c112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c112tl c112tr
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c112t⟩
theorem c112tl_closed : every (GhostNGram.checkLocal c112M c112S 2) c112tl.values = true := by
  decide +kernel
theorem c112tr_closed : every (GhostNGram.checkLocal c112M c112S 2) c112tr.values = true := by
  decide +kernel
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 2) c112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c112tl c112tr (by decide +kernel) c112tl_closed c112tr_closed
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 25027185287
noncomputable def c113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c80f2c3cb03dc00403d00cbfccf330fccf0300003000c0c3330001
noncomputable def c113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcfffc3ffff3c0fc3ffcfcfcf30fcf0f3c0cc0f333ccff3
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c113t⟩
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tl.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tr.values = true := by
  decide +kernel
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 707193287
noncomputable def c114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf303cc032c0cf0f300f4001c004c0c0000c00f03303d
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c114t⟩
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  decide +kernel
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 751889367
noncomputable def c115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc03200f8c3330300010003c000030c0d
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c115t⟩
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  decide +kernel
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 751905367
noncomputable def c116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300c803e30cc0010003c003030c0d
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c116t⟩
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  decide +kernel
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 751969367
noncomputable def c117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccc333ccc3323cf403200f80013c300ccf300000f003f003030c3d
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c117t⟩
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  decide +kernel
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 710305427
noncomputable def c118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03200380010003c0030f0c0d
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c118t⟩
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  decide +kernel
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 713505427
noncomputable def c119t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03200380010003c0030f0c0d
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c119t⟩
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  decide +kernel
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 716705427
noncomputable def c120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03200380010003c0030f0c0d
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c120t⟩
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  decide +kernel
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 719905427
noncomputable def c121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303ccc0d00c800e30f00010000c00f00000d
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c121t⟩
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  decide +kernel
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 726305427
noncomputable def c122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03200380010003c0030f0c0d
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c122t⟩
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  decide +kernel
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 729505427
noncomputable def c123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03200380010003c0030f0c0d
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c123t⟩
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  decide +kernel
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 732705427
noncomputable def c124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03200380010003c0030f0c0d
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c124t⟩
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  decide +kernel
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 735905427
noncomputable def c125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303ccc0d00c800e30f00010000c00f00000d
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c125t⟩
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  decide +kernel
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 742305427
noncomputable def c126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc0d00c803e30f00010000c00f00000d
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c126t⟩
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  decide +kernel
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 745505427
noncomputable def c127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3034c01f007c3c0003c0030f0001
noncomputable def c127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc0f333ccc3e00cb03200fbc3e
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c127t⟩
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tl.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tr.values = true := by
  decide +kernel
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 751905427
noncomputable def c128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300c803e30cc0010003c0030f0c0d
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c128t⟩
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  decide +kernel
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 758305427
noncomputable def c129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x103f0cfcf3f0c3c0003c000303c3c
noncomputable def c129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330fbc3e03cc0f23037c0d00c803e
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c129t⟩
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tl.values = true := by
  decide +kernel
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tr.values = true := by
  decide +kernel
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 761505427
noncomputable def c130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3303403200f80010003c0030f00c1
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c130t⟩
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  decide +kernel
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 764705427
noncomputable def c131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf034032fff00013034cfcf3f0c3c0003c00f0f0ffc
noncomputable def c131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f30ff8ffefff80fe33f8c3e0fc803ef0fbcfe
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c131t⟩
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tl.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tr.values = true := by
  decide +kernel
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 767905427
noncomputable def c132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03200f80010003c0030f0c0d
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c132t⟩
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  decide +kernel
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 10947113427
noncomputable def c133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03203cc0010003c0030f0c0d
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c133t⟩
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  decide +kernel
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 732777427
noncomputable def c134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf30cc80ce03f4c3d3cf40320004c3c3cf3f000003c00f3003c1
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c134t⟩
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  decide +kernel
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 764777427
noncomputable def c135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3dfff00010f04cfcf3f0c3c0003c00f0f0ffc
noncomputable def c135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcc3f203f83fe3ff7ffd33f7cfd0ff4032
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c135t⟩
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tl.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tr.values = true := by
  decide +kernel
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 716785427
noncomputable def c136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300c800e03380010003c0030f0c3d
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c136t⟩
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  decide +kernel
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 726385427
noncomputable def c137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3380f300c8c3d3cf43323cf3cc030f03000003c00fc00001
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c137t⟩
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  decide +kernel
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part018
