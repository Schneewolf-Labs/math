import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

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

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part018
noncomputable def c138M : Machine 4 := unpackMachine4 729585427
noncomputable def c138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc04c3dfcf0cfc0004c3cf0f3f000003c00f300f3c
noncomputable def c138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcc0ce333bcce00c83320cf4f3dfcf40f2
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c138t⟩
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tl.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tr.values = true := by
  decide +kernel
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 732785427
noncomputable def c139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce03cc03230f4f3d0cc8c3c3cf3f000003c00f300001
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c139t⟩
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  decide +kernel
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 742385427
noncomputable def c140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03203f80010003c0030f0c3d
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c140t⟩
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  decide +kernel
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 745585427
noncomputable def c141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03203f80010003c0030f0c3d
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c141t⟩
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  decide +kernel
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 758385427
noncomputable def c142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc0007cfc0ff0ffc30f3c3c0003c000f00cfc
noncomputable def c142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccfef3f80f303c83f230f7c3d00c80fe
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c142t⟩
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tl.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tr.values = true := by
  decide +kernel
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 761585427
noncomputable def c143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf330f403203f80010003c0030f03c1
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c143t⟩
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  decide +kernel
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 764785427
noncomputable def c144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f4ffcfff0001f0f0cfc0003c0030f3cfc
noncomputable def c144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccffefff80f333fbcfe00c83f203f83fe
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c144t⟩
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tl.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tr.values = true := by
  decide +kernel
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 10947193427
noncomputable def c145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3033c03230f4f3d0cc8c3c3cf3f000003c00f300001
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c145t⟩
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  decide +kernel
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 5827105467
noncomputable def c146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230c800dc034032f0f00010000c0030f3001
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00f033f0cf33cfcf300cc0f3c3cc00f
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c146t⟩
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tl.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 8387041467
noncomputable def c147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3320004032f0c833c000030030f0f3c
noncomputable def c147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3fff233cbcf23fc80f3
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c147t⟩
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tl.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tr.values = true := by
  decide +kernel
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 9667073467
noncomputable def c148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333fc3203cc30d0000c3c0004032
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c148t⟩
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  decide +kernel
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 9667089467
noncomputable def c149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfffcbf32f3c80f3f0c830d00c8f3c0000c3c0004332
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c149t⟩
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  decide +kernel
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 9667097467
noncomputable def c150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfffcbf32f3c80f3f0c830d00c8f3c0000c3c0004332
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c150t⟩
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  decide +kernel
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 9667105467
noncomputable def c151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfffcbf32f3c80f3f0c830d00c8f3c0000c3c0004332
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c151t⟩
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  decide +kernel
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 9667113467
noncomputable def c152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32000400d0c34c3c0000c003c00f3c
noncomputable def c152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c0f3333fff20ccbf32f3c8033
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c152t⟩
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tl.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tr.values = true := by
  decide +kernel
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 9667129467
noncomputable def c153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf00cbc3203cc0010000cc030f033d
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c153t⟩
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  decide +kernel
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 9667153467
noncomputable def c154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf33cfc3203cfcf3fcf433d3cf7c3c0000c3c0004032
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c154t⟩
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  decide +kernel
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 9667193467
noncomputable def c155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfffcbf32f3c80f3f0c833d00c8f3c0000c3c0004332
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c155t⟩
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  decide +kernel
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 10953441467
noncomputable def c156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c00e0c380f303040320000c3c0007c32
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c156t⟩
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  decide +kernel
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 10959841467
noncomputable def c157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c30e03cc0320000c3c0007c32
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c157t⟩
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  decide +kernel
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 10966241467
noncomputable def c158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0c3bcf2ffc80f30cc8032f0c8f3c0000c3c0007f32
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c158t⟩
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  decide +kernel
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 10969441467
noncomputable def c159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0c3bcf2ffc80f30cc8032f0c8f3c0000c3c0007f32
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c159t⟩
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  decide +kernel
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 10985441467
noncomputable def c160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3032f0c8cc1f30403200070010000c3cf0f0c01
noncomputable def c160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ccf3f3ccccffcf80f30cfb33e3cfb0f3
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c160t⟩
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tl.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tr.values = true := by
  decide +kernel
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 10991841467
noncomputable def c161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf33cff3e03cfcf30cf8032f0cbc3c0000c3c0004f3e
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c161t⟩
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  decide +kernel
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 10998241467
noncomputable def c162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccbf320c04032f0c8cfc3ff0c3c00000c03cf0001
noncomputable def c162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcffff80f30fcc33efcfbff2f3c83f2f0fbcfe
noncomputable def c162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c162tl c162tr
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c162t⟩
theorem c162tl_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tl.values = true := by
  decide +kernel
theorem c162tr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tr.values = true := by
  decide +kernel
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c162tl c162tr (by decide +kernel) c162tl_closed c162tr_closed
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 11001441467
noncomputable def c163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c0f3333c03ef3cbff20cf833200cbc32000400030f0f3c0307f32
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c163t⟩
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  decide +kernel
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 12227049467
noncomputable def c164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x323cf00010034f000000c000c00c3c
noncomputable def c164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf03cc30f333fff20ccbf32f3c8033
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c164t⟩
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tl.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tr.values = true := by
  decide +kernel
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 12227065467
noncomputable def c165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32000400d00c8c3c0000c003c00f3c
noncomputable def c165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333c033fccbcf2ffc80f3
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c165t⟩
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tl.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tr.values = true := by
  decide +kernel
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 12227073467
noncomputable def c166t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c30cf00cccf032030cc00f300c3400010303430c00000033000c0f00032
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c166t⟩
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 2) c166t.values = true := by
  decide +kernel
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 12227089467
noncomputable def c167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32000400d00c8c3c0000c003c00f3c
noncomputable def c167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333c033fccbcf2ffc80f3
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c167t⟩
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tl.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tr.values = true := by
  decide +kernel
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 12227097467
noncomputable def c168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32000400d00c8c3c0000c003c00f3c
noncomputable def c168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333c033fccbcf2ffc80f3
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c168t⟩
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tl.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tr.values = true := by
  decide +kernel
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 12227105467
noncomputable def c169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32000400d00c8c3c0000c003c00f3c
noncomputable def c169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333c033fccbcf2ffc80f3
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c169t⟩
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tl.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tr.values = true := by
  decide +kernel
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 12227153467
noncomputable def c170tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4e252d480013294b520176ca52d48bddb294b5201768007d3800000000402f768000a9c00220002ab2f768007d38
noncomputable def c170tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2201bdda776352000480eed60bdda03bb582f76bb12d48bddb894b520004bb12d4805daec4b5201769dd8d48
noncomputable def c170tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 100632177992) c170tlll c170tllr
noncomputable def c170tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17bca5abb505ee776aed6f7b9ddabb5002f296aed417b80fabb50001296ae94000625aba5002e03eaed6f7b80fabb5
noncomputable def c170tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2000058abdeeec6aed6eda8000382046a0000e0800bbb1abb5002f896aed417be25abb5bdef896aed417bbb1abb5
noncomputable def c170tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3263045151669) c170tlrl c170tlrr
noncomputable def c170tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31304613) c170tll c170tlr
noncomputable def c170trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4a5295f000003bb11ef7680077570022001dd5c17b80eec370001894920c0001dd84830000002e24ef7b80eec37
noncomputable def c170trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17bbb1295fbdef894a57c0003b1295f002eec4a57c00be25295f05ef294a57ef7bca5295f0001894a57c17be25295f
noncomputable def c170trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3164940639) c170trll c170trlr
noncomputable def c170trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17bca526eb002e03b9baef7b80ee6eb002f2949bac17b80076eb002e776257c17b9dd895fbdee776257ef7b80076eb
noncomputable def c170trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbdee7761baef7bbb126eb05ee7761bac00bbb126eb002f8949bac17be2526ebbdef8949bac17bbb126eb
noncomputable def c170trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3263045117675) c170trrl c170trrr
noncomputable def c170tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3263029127519) c170trl c170trr
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77931651) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x7761d89625294a403b80038000), (unpackWindows 6 3 5 0x2f7b82f7002e0046f768000), c170t⟩
theorem c170tlll_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tlll.values = true := by
  decide +kernel
theorem c170tllr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tllr.values = true := by
  decide +kernel
theorem c170tll_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 100632177992) c170tlll c170tllr (by decide +kernel) c170tlll_closed c170tllr_closed
theorem c170tlrl_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tlrl.values = true := by
  decide +kernel
theorem c170tlrr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tlrr.values = true := by
  decide +kernel
theorem c170tlr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3263045151669) c170tlrl c170tlrr (by decide +kernel) c170tlrl_closed c170tlrr_closed
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31304613) c170tll c170tlr (by decide +kernel) c170tll_closed c170tlr_closed
theorem c170trll_closed : every (GhostNGram.checkLocal c170M c170S 2) c170trll.values = true := by
  decide +kernel
theorem c170trlr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170trlr.values = true := by
  decide +kernel
theorem c170trl_closed : every (GhostNGram.checkLocal c170M c170S 2) c170trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3164940639) c170trll c170trlr (by decide +kernel) c170trll_closed c170trlr_closed
theorem c170trrl_closed : every (GhostNGram.checkLocal c170M c170S 2) c170trrl.values = true := by
  decide +kernel
theorem c170trrr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170trrr.values = true := by
  decide +kernel
theorem c170trr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3263045117675) c170trrl c170trrr (by decide +kernel) c170trrl_closed c170trrr_closed
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3263029127519) c170trl c170trr (by decide +kernel) c170trl_closed c170trr_closed
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 2) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77931651) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 12227193467
noncomputable def c171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32000403d00c8c3c0000c003c00f3c
noncomputable def c171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333c033fccbcf2ffc80f3
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c171t⟩
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tl.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tr.values = true := by
  decide +kernel
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 21196641467
noncomputable def c172t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f333fcccef0cb00e03cc001c0043fc0000c3ccff0032
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c172t⟩
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  decide +kernel
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 21206241467
noncomputable def c173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c8cf200c80010c07c320ff0f3c33f0c3c00003c00cf0ffc
noncomputable def c173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc3f3ff380f333fcccef33bff20fc8ff2f038fce
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c173t⟩
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tl.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tr.values = true := by
  decide +kernel
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 21212641467
noncomputable def c174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8032f0c83fc0000c3c3cf0001
noncomputable def c174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0f333fcccef3cbff20c38fce
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c174t⟩
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tl.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tr.values = true := by
  decide +kernel
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 21215841467
noncomputable def c175tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff0cfc0ff0f3c00000c030f00fc
noncomputable def c175tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80f2f3c83320c04032f0cbf32
noncomputable def c175tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c175tll c175tlr
noncomputable def c175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcf3f33fcc3f0fcc03f0cfffcef338fcefc38c0ef038f0e33380f3
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c175t⟩
theorem c175tll_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tll.values = true := by
  decide +kernel
theorem c175tlr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tlr.values = true := by
  decide +kernel
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c175tll c175tlr (by decide +kernel) c175tll_closed c175tlr_closed
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tr.values = true := by
  decide +kernel
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 21222241467
noncomputable def c176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff3fbc3233f80f30004ffcfff3c3c0000c3c0ff0032
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c176t⟩
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  decide +kernel
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 21228641467
noncomputable def c177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff3fbc3e33f80f300cbffc00043fc0000c3c3ff3c32
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c177t⟩
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  decide +kernel
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 21238241467
noncomputable def c178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff0c8cfe03cc0010000c3c0ff0032
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c178t⟩
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  decide +kernel
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 21244641467
noncomputable def c179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20004032f0c83fc0000c3c33f0ffc
noncomputable def c179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc0f30fccffe33fbcfe0ffbffe
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c179t⟩
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tl.values = true := by
  decide +kernel
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tr.values = true := by
  decide +kernel
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 21247841467
noncomputable def c180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3203c80010c0403233f03fc00003c030f0ffc
noncomputable def c180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3f333fc3ff3ffbffef0f8cfef3f80f3
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c180t⟩
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tl.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tr.values = true := by
  decide +kernel
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 22467057467
noncomputable def c181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc032f0c80f300340cd0000c3c00043cd
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c181t⟩
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  decide +kernel
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 22467089467
noncomputable def c182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff03cccfff3c8332fccbff200c80010f34c3c00003003cf3c32
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c182t⟩
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  decide +kernel
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 22467105467
noncomputable def c183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfffffcbf32f3c80f3f0c83cd00c8f3c0000c3c0004332
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c183t⟩
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  decide +kernel
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 22467113467
noncomputable def c184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30d0f34f3c000400d3300fc00000c003c00c3c
noncomputable def c184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc33303cccfff3cbff2f0c8332fcc8033
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c184t⟩
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tl.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tr.values = true := by
  decide +kernel
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 22467137467
noncomputable def c185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf0f4cfdf3f40010000c3cf0f3c01
noncomputable def c185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff33cfcf333ffc32fff4032c0c80f3
noncomputable def c185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c185tl c185tr
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c185t⟩
theorem c185tl_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tl.values = true := by
  decide +kernel
theorem c185tr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tr.values = true := by
  decide +kernel
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c185tl c185tr (by decide +kernel) c185tl_closed c185tr_closed
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 22467153467
noncomputable def c186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc3203cc3fd0000c3c0004032
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c186t⟩
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  decide +kernel
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 23759841467
noncomputable def c187tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c33803ce03fc803f23cfc8fff23c0c80001000c833fc00000303c0fff0f0f2
noncomputable def c187tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3ffc3fff0cffc03fff0ffc0ffff03ffc03f003fc00f303f38ffce03fcc30ff
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c187t⟩
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tl.values = true := by
  decide +kernel
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tr.values = true := by
  decide +kernel
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 2) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 23766241467
noncomputable def c188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff03cccffffcbf32f3c83cef0c800100c8c3c00003003cf0332
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c188t⟩
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  decide +kernel
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 23791841467
noncomputable def c189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3fe03cc0320000c3c0007c32
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c189t⟩
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  decide +kernel
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 23798241467
noncomputable def c190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32000430100c8cfc00003c030f0ffc
noncomputable def c190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc0f30fcc3fe0fcbc3ef3fbffe
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c190t⟩
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tl.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tr.values = true := by
  decide +kernel
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 23801441467
noncomputable def c191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc0fe0ff80f30f040320000c3c0007c32
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c191t⟩
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  decide +kernel
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 25039841467
noncomputable def c192tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x88040f88000382ae6a03b73d139ab6edcf4ae6adbb73d000480edcdc0012dbb737139a8000ccc0000000040000780008acae6a000333139a80edcf4
noncomputable def c192tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4e74000267eb9d000099f000076dd20c0005db74830000002de4f35c9db7d36027376df4db35c8007d360008000162809c8007d36027276df4db35cddb7d36
noncomputable def c192tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3529523594114) c192tll c192tlr
noncomputable def c192trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4e6a001db9eb9a80076e7ae7403b7b7d39d36ededfae74dbb7b7c09cb6edbd7cd72dbb6f5c09c80edbd7000003b6efc00780076c7cd7203b6f5d39d00ededf
noncomputable def c192trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x9cddbdaebcd7376f6baf35c8013aeb027276f6baf35c9dbdaeb4e6b76ddb9eb9addb76e74e6a76ddb9eb9a9db76e7001376ddb9c09c8013aeb
noncomputable def c192tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1239119591) c192trl c192trr
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57596839) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2edb9db76dda03b40038000), (unpackWindows 7 3 5 0x19ae409cd7354e6a003c0048000), c192t⟩
theorem c192tll_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tll.values = true := by
  decide +kernel
theorem c192tlr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tlr.values = true := by
  decide +kernel
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3529523594114) c192tll c192tlr (by decide +kernel) c192tll_closed c192tlr_closed
theorem c192trl_closed : every (GhostNGram.checkLocal c192M c192S 2) c192trl.values = true := by
  decide +kernel
theorem c192trr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192trr.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1239119591) c192trl c192trr (by decide +kernel) c192trl_closed c192trr_closed
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 2) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57596839) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 25062241467
noncomputable def c193tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x480edbd4cdf203b6f3137cb66dbcccdf2d9b6f3000780008ac0000000040137c800089ccdf2000227137c80edbcc
noncomputable def c193tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9bcdb3cb6be6e001f2d809b9db3cb6be6e76cf2d8002000058a000000088040f88000382be620000e0809b8007cb6
noncomputable def c193tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1265032148) c193tll c193tlr
noncomputable def c193trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x49db36df001e001db1d37c80076c7cdf2001db1c000366daa7000076d520c0004db54830000002de4c00000edabf
noncomputable def c193trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbe6ed9b679ef9b80ed9e7026ed9b679f37ccdb36dfcdf276cdb7c004cdb36df4df336cdb7c09b80ed9e7
noncomputable def c193tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1339121415903) c193trl c193trr
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3271638596790) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26d99db36cda03b40038000), (unpackWindows 7 3 5 0x19be537cdf37026e003c0048000), c193t⟩
theorem c193tll_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tll.values = true := by
  decide +kernel
theorem c193tlr_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tlr.values = true := by
  decide +kernel
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1265032148) c193tll c193tlr (by decide +kernel) c193tll_closed c193tlr_closed
theorem c193trl_closed : every (GhostNGram.checkLocal c193M c193S 2) c193trl.values = true := by
  decide +kernel
theorem c193trr_closed : every (GhostNGram.checkLocal c193M c193S 2) c193trr.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1339121415903) c193trl c193trr (by decide +kernel) c193trl_closed c193trr_closed
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 2) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3271638596790) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 25071841467
noncomputable def c194tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc0ff33c3f8f3fe3fff80001000c833fc00000303c0fff0f032
noncomputable def c194tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff03ffc3fff00ffc33ff0c3fcf0fffc3fcf3ff
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c194tl c194tr
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c194t⟩
theorem c194tl_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tl.values = true := by
  decide +kernel
theorem c194tr_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tr.values = true := by
  decide +kernel
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 2) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 710305487
noncomputable def c195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d0004c01f004c3c0003000f003c3c
noncomputable def c195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f0cc0f333ccc0e00cb032003bc0e
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c195t⟩
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tl.values = true := by
  decide +kernel
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tr.values = true := by
  decide +kernel
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 713505487
noncomputable def c196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3f0cc0f3303800ec03bc0ef0370013034c3c0003c000004032
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c196t⟩
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  decide +kernel
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 716705487
noncomputable def c197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cc0f333cfc0e0038c0ef0cc0323037c0df0f0000f000c3c0007032
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c197t⟩
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  decide +kernel
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 726305487
noncomputable def c198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf330cfc333038032003bc0e3037c3c000403c0003c0030f3c0d
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c198t⟩
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  decide +kernel
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 729505487
noncomputable def c199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3303ccc0e00c800ef03800d3034c3c0003c000007c0d
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c199t⟩
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  decide +kernel
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 732705487
noncomputable def c200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cc0f30038c0ef038c0df034c3c0003c000004032
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c200t⟩
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  decide +kernel
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 742305487
noncomputable def c201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cc0f330f803200fbc3e30340010037c000000c0030f3c0d
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c201t⟩
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  decide +kernel
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 745505487
noncomputable def c202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d3007c013037c3c0003c0030f0001
noncomputable def c202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc0f333cfc3ec0c803e30fbc33
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c202t⟩
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tl.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tr.values = true := by
  decide +kernel
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 751905487
noncomputable def c203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3303cfc3e00f8c3e30ccc0df034c3c0003c000004032
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c203t⟩
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  decide +kernel
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 761505487
noncomputable def c204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c37f0d30340010307c0d3cf0c3cf0f3f000003c00f303f3c
noncomputable def c204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfcf3f0ccf3efcfbf33f0f803e30f80323337ccd0cc833e
noncomputable def c204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c204tl c204tr
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c204t⟩
theorem c204tl_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tl.values = true := by
  decide +kernel
theorem c204tr_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tr.values = true := by
  decide +kernel
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c204tl c204tr (by decide +kernel) c204tl_closed c204tr_closed
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 22467113487
noncomputable def c205tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0d00034f00d0f0f3f0c00c0f00001fcc03fc000cc03f0000000030000f00030c0
noncomputable def c205tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0fc3c3f3ccccfc3300ccc00f33c0cc0c32000cc00cd00c34f30d000c80c33
noncomputable def c205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64525) c205tl c205tr
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c205t⟩
theorem c205tl_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tl.values = true := by
  decide +kernel
theorem c205tr_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tr.values = true := by
  decide +kernel
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 2) c205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64525) c205tl c205tr (by decide +kernel) c205tl_closed c205tr_closed
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 3267169487
noncomputable def c206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x4cfcf3f00fc0003c0030f30fc
noncomputable def c206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f0f3303fc3330f7c3d00c80f3
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c206t⟩
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tl.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tr.values = true := by
  decide +kernel
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 4547169487
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d33f3cfc0007c3c0003c0030f00fc
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcf3303c0f300cb032f0cccf3
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 16067169487
noncomputable def c208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0133f3cfc0007c3c0003c0030f00fc
noncomputable def c208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33cfcf330ffc33f0f4032c0c80f3
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c208t⟩
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tl.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tr.values = true := by
  decide +kernel
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 713577487
noncomputable def c209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f403d30f7c3d00040c10003c0030f03c1
noncomputable def c209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0ce0f3bc33fff4032f3f43fd3ff400e
noncomputable def c209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c209tl c209tr
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c209t⟩
theorem c209tl_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tl.values = true := by
  decide +kernel
theorem c209tr_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tr.values = true := by
  decide +kernel
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c209tl c209tr (by decide +kernel) c209tl_closed c209tr_closed
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 716777487
noncomputable def c210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd30f7c3d03f40010003c0030f03c1
noncomputable def c210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf303383cef0cc0320ff4ffdfff400e
noncomputable def c210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c210tl c210tr
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c210t⟩
theorem c210tl_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tl.values = true := by
  decide +kernel
theorem c210tr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tr.values = true := by
  decide +kernel
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c210tl c210tr (by decide +kernel) c210tl_closed c210tr_closed
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 745577487
noncomputable def c211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd30f7c3d03f40010003c0030f03c1
noncomputable def c211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3fef0cc0320ff4ffdfff40fe
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c211t⟩
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tl.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tr.values = true := by
  decide +kernel
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 710385487
noncomputable def c212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d000700130f703c0003c0000f0c3c
noncomputable def c212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cfc3303cfcce033b0ce3338c33
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c212t⟩
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tl.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tr.values = true := by
  decide +kernel
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 716785487
noncomputable def c213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8c3df0f40010003c0030f3001
noncomputable def c213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cfc3303ccccec0380cec33bcce
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c213t⟩
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tl.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tr.values = true := by
  decide +kernel
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 726385487
noncomputable def c214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x4c3d0cf0f3cfcf3cc030f03000003c00fc03c3c
noncomputable def c214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3f0cff3303cc0ce33380323cf7f3d0ccbcce
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c214t⟩
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tl.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tr.values = true := by
  decide +kernel
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 732785487
noncomputable def c215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf4032f0f400130f4f3d3cf0c3cf0f3f000003c00f303f3c
noncomputable def c215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3f3cfc33333bccefcccf0efc3bc0e0038c0e0c380ce
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c215t⟩
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tl.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tr.values = true := by
  decide +kernel
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 742385487
noncomputable def c216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3303cccfe00c80fef3f800130f4c3c0003c00f0f3c3d
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c216t⟩
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  decide +kernel
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 745585487
noncomputable def c217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cc0f303f8cfef3f8c3df0f4c3c0003c000004032
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c217t⟩
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  decide +kernel
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 8428641567
noncomputable def c218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff203cbcf20cc8032f0cbf323ff3f3c33f033c0000c3c3cf0001
noncomputable def c218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcf0fcfffe03ccccf0ff8cfef3fbf3ef0f8f3e03f8ffe
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c218t⟩
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tl.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tr.values = true := by
  decide +kernel
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 21228641567
noncomputable def c219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f230f800100cbc320ff0ffc0000c3c33f3ffc
noncomputable def c219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0f30fcccff0ff8ffe03f8cfef3fbffe
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c219t⟩
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tl.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tr.values = true := by
  decide +kernel
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 22502241587
noncomputable def c220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0fe03cc3c10000c3c0004032
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c220t⟩
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  decide +kernel
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 11011089387
noncomputable def c221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3003c03300cb03203ccc013034c0c000000c0007c0d
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c221t⟩
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  decide +kernel
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 21251089387
noncomputable def c222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c37f0d30343013c07c0d000430c3c3000c00000c03030c01
noncomputable def c222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff300fccf300cc0f30fcf33203cb032f3340320ccb0f2
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c222t⟩
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tl.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tr.values = true := by
  decide +kernel
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 23811089387
noncomputable def c223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0d3337c0d3c04c0d3c34f0c0004c0c000000c0c30c01
noncomputable def c223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcc03f03cccf30fcc0f2c3c833200cb032ccc8033
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c223t⟩
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tl.values = true := by
  decide +kernel
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tr.values = true := by
  decide +kernel
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 25091089387
noncomputable def c224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf300fc03300cb03203ccc013034c0c000000c0007c0d
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c224t⟩
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  decide +kernel
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 783889547
noncomputable def c225tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf003cc0f0c3c0c0330000030003000f00
noncomputable def c225tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d330400dc0340c1c004c013c070c1
noncomputable def c225tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c225tll c225tlr
noncomputable def c225trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cb0320ccb332c337ccd3c37f0d0334032
noncomputable def c225trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff303cf0f333cc033c03830ecc38333
noncomputable def c225tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c225trl c225trr
noncomputable def c225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c225tl c225tr
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c225t⟩
theorem c225tll_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tll.values = true := by
  decide +kernel
theorem c225tlr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tlr.values = true := by
  decide +kernel
theorem c225tl_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c225tll c225tlr (by decide +kernel) c225tll_closed c225tlr_closed
theorem c225trl_closed : every (GhostNGram.checkLocal c225M c225S 1) c225trl.values = true := by
  decide +kernel
theorem c225trr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225trr.values = true := by
  decide +kernel
theorem c225tr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c225trl c225trr (by decide +kernel) c225trl_closed c225trr_closed
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c225tl c225tr (by decide +kernel) c225tl_closed c225tr_closed
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 815889547
noncomputable def c226tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3c0cf303cfc0003c30f0300cc00c000003000f000f00
noncomputable def c226tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30400d03070c13304c01f0040013cf3f3cc007f01
noncomputable def c226tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c226tll c226tlr
noncomputable def c226trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb332f334032c0c80cdc334f0d3037c0dfc34ccd
noncomputable def c226trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff3c3cccf3f3ccc333ccc33e00fb03eccf80f3
noncomputable def c226tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c226trl c226trr
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c226t⟩
theorem c226tll_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tll.values = true := by
  decide +kernel
theorem c226tlr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tlr.values = true := by
  decide +kernel
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c226tll c226tlr (by decide +kernel) c226tll_closed c226tlr_closed
theorem c226trl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226trl.values = true := by
  decide +kernel
theorem c226trr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226trr.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c226trl c226trr (by decide +kernel) c226trl_closed c226trr_closed
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 8479905207
noncomputable def c227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3003c0330038c0e03cfc0d00c8c0100000013037032
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c227t⟩
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  decide +kernel
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 14879905207
noncomputable def c228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f03cccf3303b0320038033f03400d30340010000c003004032
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c228t⟩
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  decide +kernel
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 21279905207
noncomputable def c229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcb0323334f0dfc37ccd30343013c0400100000c03007c0d
noncomputable def c229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff300fccf300cc0f30fccc0e0c3b0f2ccc80f20038f0e
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c229t⟩
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tl.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tr.values = true := by
  decide +kernel
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 22566313207
noncomputable def c230tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3307cc10304f01fc070c13004001c004f000000c003303c01
noncomputable def c230tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c8ccd03370cdf33730d3c37c0dc034c0d0c37f0d
noncomputable def c230tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c230tll c230tlr
noncomputable def c230trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccff330cccc33f0cf33300cc33eccf803ecccb0f2c0fb033
noncomputable def c230trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc33f30ffc3fccffff300ffcf3c3cccf33fcf03f
noncomputable def c230tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c230trl c230trr
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c230t⟩
theorem c230tll_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tll.values = true := by
  decide +kernel
theorem c230tlr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tlr.values = true := by
  decide +kernel
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c230tll c230tlr (by decide +kernel) c230tll_closed c230tlr_closed
theorem c230trl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230trl.values = true := by
  decide +kernel
theorem c230trr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230trr.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c230trl c230trr (by decide +kernel) c230trl_closed c230trr_closed
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 8451145287
noncomputable def c231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333fc3203ccc3d000030c0004032
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c231t⟩
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  decide +kernel
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 8451145327
noncomputable def c232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfffcbf32f3c80f3f0c8f3d00c8001000030c30f4332
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c232t⟩
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  decide +kernel
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 8451145347
noncomputable def c233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfffcbf32f3c80f3f0c8f3d00c8001000030c30f4332
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c233t⟩
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  decide +kernel
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 8451145367
noncomputable def c234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfffcbf32f3c80f3f0c8f3d00c8001000030c30f4332
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c234t⟩
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  decide +kernel
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 8451145427
noncomputable def c235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc8c3d0cf4f3d3f0033c00003003300001
noncomputable def c235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0f3333c3cff3c8ff20ccbf3233cbff2
noncomputable def c235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c235tl c235tr
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c235t⟩
theorem c235tl_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tl.values = true := by
  decide +kernel
theorem c235tr_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tr.values = true := by
  decide +kernel
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c235tl c235tr (by decide +kernel) c235tl_closed c235tr_closed
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 8451145467
noncomputable def c236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3323cf4032f0c800100003000cf0c3d
noncomputable def c236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3fff233cbcf23fc80f3
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c236t⟩
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tl.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tr.values = true := by
  decide +kernel
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 8451145487
noncomputable def c237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf33cfc3203cfcf3f0f400130f4f3c000033cfcf0032
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c237t⟩
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  decide +kernel
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 8451145587
noncomputable def c238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfffcbf32f3c80f3f0c8f3d00c8001000033c30f4332
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c238t⟩
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  decide +kernel
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 11014345207
noncomputable def c239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3233f7cfd30f4f01fc07c3df00400130040c00003000c300301
noncomputable def c239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfffccccf0fcccf3f3ccff3fc3830e3c3b0f2f0c80f2f0380f3
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c239t⟩
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tl.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tr.values = true := by
  decide +kernel
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 11030345207
noncomputable def c240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0c3bcf2ffc80f30cc8032f0c8c3d00000013cf7f32
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c240t⟩
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  decide +kernel
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 11046345207
noncomputable def c241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc8f3d00cbc320004c3d0000cc03f0033d
noncomputable def c241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf03ccccf0f3fff233cbcf23fc833e
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c241t⟩
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tl.values = true := by
  decide +kernel
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tr.values = true := by
  decide +kernel
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 12294345207
noncomputable def c242tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x96db6e8ed025aeb3a3b40969f6e8ed025a001e3b4004d9d6c590013b75b16409680ee8ed001203bb165b1680008ad4b62000a924000000220100000000401b190000100001a00022b40049dd6c59
noncomputable def c242tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4b627def6e92d8db7bdba4b6203ef6e92d8d9d6dba4b63b75b6e92d8badbdba0270001f6e92d8800091e4b62001f6e8002000058a03620000e0a2d880003826c6800016292d89dd6dba
noncomputable def c242tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40516380909) c242tll c242tlr
noncomputable def c242trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x12eb3acdc0049f6eb37000003bacdc00059d6b270001b75ac9d2d880eeb370000eb5920c09c6f6edda0000775920c09c1f6edda027003bb76809c3acedda02716dbb768000000b693
noncomputable def c242trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x13676db8c004eddb6e3001203edb8c096ef7b7474b62002db4c0049ddb6e3025a7dedd1c09680fb747025aeb6dd1db1680077470013bdbacdc0068007747025a7759d1c096db7b747
noncomputable def c242tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1303833399) c242trl c242trr
noncomputable def c242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1295183756730) c242tl c242tr
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1bdeedbd9f7b75b603ef6eb59d63badbdbadb71f6e759c03b80038000), (unpackWindows 6 3 5 0x12d8b62d025a00340048000), c242t⟩
theorem c242tll_closed : every (GhostNGram.checkLocal c242M c242S 2) c242tll.values = true := by
  decide +kernel
theorem c242tlr_closed : every (GhostNGram.checkLocal c242M c242S 2) c242tlr.values = true := by
  decide +kernel
theorem c242tl_closed : every (GhostNGram.checkLocal c242M c242S 2) c242tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40516380909) c242tll c242tlr (by decide +kernel) c242tll_closed c242tlr_closed
theorem c242trl_closed : every (GhostNGram.checkLocal c242M c242S 2) c242trl.values = true := by
  decide +kernel
theorem c242trr_closed : every (GhostNGram.checkLocal c242M c242S 2) c242trr.values = true := by
  decide +kernel
theorem c242tr_closed : every (GhostNGram.checkLocal c242M c242S 2) c242tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1303833399) c242trl c242trr (by decide +kernel) c242trl_closed c242trr_closed
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 2) c242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1295183756730) c242tl c242tr (by decide +kernel) c242tl_closed c242tr_closed
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 12326345207
noncomputable def c243tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x25ab73a3b4004b9d6c590013b75b16409680078ed001a00022b52d88002acd00000000401b1980001000000000880400480eec59
noncomputable def c243tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4b63bdef6e92d8816edba4b62b76f6e92d8bb7bdba6c6a00016292d8800099e025bbdba3b40d880003820008000162809c0007dba
noncomputable def c243tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40461854957) c243tll c243tlr
noncomputable def c243trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x12edbacdc0006dd6b27000003bacdc004adceb370000eb5920c000000b6930270edbb76809c6f6edda0000775920c00039d6b27
noncomputable def c243trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4eddb6e34b62002dd5c00480fb6e30012e76db8c096bb7b747001a001dd1c096816e747025ab76dd1c096ef7b747
noncomputable def c243tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1324804919) c243trl c243trr
noncomputable def c243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41923964378) c243tl c243tr
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x6f7b76f6b76f6eb39d6dedcedb96e7016e01dc002c0038000), (unpackWindows 5 3 5 0x25b1025a00340048000), c243t⟩
theorem c243tll_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tll.values = true := by
  decide +kernel
theorem c243tlr_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tlr.values = true := by
  decide +kernel
theorem c243tl_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40461854957) c243tll c243tlr (by decide +kernel) c243tll_closed c243tlr_closed
theorem c243trl_closed : every (GhostNGram.checkLocal c243M c243S 2) c243trl.values = true := by
  decide +kernel
theorem c243trr_closed : every (GhostNGram.checkLocal c243M c243S 2) c243trr.values = true := by
  decide +kernel
theorem c243tr_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1324804919) c243trl c243trr (by decide +kernel) c243trl_closed c243trr_closed
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 2) c243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41923964378) c243tl c243tr (by decide +kernel) c243tl_closed c243tr_closed
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 21251145227
noncomputable def c244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc032f0c80f30f30001000000c0330c3d
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c244t⟩
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  decide +kernel
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 21251145327
noncomputable def c245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff03cccfff3c8332fccbff200c8c3d3cf43cc00003000007c32
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c245t⟩
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  decide +kernel
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 21251145367
noncomputable def c246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfffffcbf32f3c80f3f0c8f3d00c800100003cc30f4332
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c246t⟩
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  decide +kernel
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 21251145427
noncomputable def c247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0f333fc03230f7c3df0cbffc0ff0ffc33f0000f003c3cf3f0001
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c247t⟩
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  decide +kernel
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 21251145487
noncomputable def c248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc3203ccc3d00003fc0004032
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c248t⟩
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  decide +kernel
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 23830345207
noncomputable def c249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff03cccffffcbf32f3c83cef0c8f3d00c8001000030030f4332
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c249t⟩
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  decide +kernel
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 14851169287
noncomputable def c250tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc330030c0cc3000cc00030300c0000003000cc000c0c0
noncomputable def c250tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ccccc3000ccc0333300c0f3033cc00c030330c
noncomputable def c250tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52416) c250tlll c250tllr
noncomputable def c250tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc00733cc000070001c0f30c3cccc330cccc00f3033cc
noncomputable def c250tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303dc00f4c03d0c0f73301c0c04c3010cc04003d
noncomputable def c250tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 769) c250tlrl c250tlrr
noncomputable def c250tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c250tll c250tlr
noncomputable def c250trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3f4f0fd0f3f73cfdcccf430fd00cf7033d30cf730fd
noncomputable def c250trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3c33c8ccf2300ccc0f2300c800f2c03c80cf2
noncomputable def c250trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c250trll c250trlr
noncomputable def c250trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f3c0fccc3f30cfccccf3303cc30f3cc3cc03f3
noncomputable def c250trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccff303fc0cffc33fc00ffc00fcc03fc0cff00ff
noncomputable def c250trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 63) c250trrl c250trrr
noncomputable def c250tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196851) c250trl c250trr
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x330ccc00), c250t⟩
theorem c250tlll_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tlll.values = true := by
  decide +kernel
theorem c250tllr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tllr.values = true := by
  decide +kernel
theorem c250tll_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52416) c250tlll c250tllr (by decide +kernel) c250tlll_closed c250tllr_closed
theorem c250tlrl_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tlrl.values = true := by
  decide +kernel
theorem c250tlrr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tlrr.values = true := by
  decide +kernel
theorem c250tlr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 769) c250tlrl c250tlrr (by decide +kernel) c250tlrl_closed c250tlrr_closed
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c250tll c250tlr (by decide +kernel) c250tll_closed c250tlr_closed
theorem c250trll_closed : every (GhostNGram.checkLocal c250M c250S 2) c250trll.values = true := by
  decide +kernel
theorem c250trlr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250trlr.values = true := by
  decide +kernel
theorem c250trl_closed : every (GhostNGram.checkLocal c250M c250S 2) c250trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c250trll c250trlr (by decide +kernel) c250trll_closed c250trlr_closed
theorem c250trrl_closed : every (GhostNGram.checkLocal c250M c250S 2) c250trrl.values = true := by
  decide +kernel
theorem c250trrr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250trrr.values = true := by
  decide +kernel
theorem c250trr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 63) c250trrl c250trrr (by decide +kernel) c250trrl_closed c250trrr_closed
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196851) c250trl c250trr (by decide +kernel) c250trl_closed c250trr_closed
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 2) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 774369387
noncomputable def c251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cff3303cf333c0383333cccc3d3307cc1000400003330ccc004032
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c251t⟩
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  decide +kernel
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 777569387
noncomputable def c252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cff3303cf333c0383333cccc3d3307cc1000400003330ccc004032
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c252t⟩
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  decide +kernel
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 780769387
noncomputable def c253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cff3303cf333c0383333cccc3d3307cc1000400003330ccc004032
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c253t⟩
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  decide +kernel
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 790369387
noncomputable def c254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3d3cf4fc10c04cc100f40cc0f30f000000c000300001
noncomputable def c254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f3c33b3ce0ccc3f2c0383323ff403203cb30e
noncomputable def c254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c254tl c254tr
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c254t⟩
theorem c254tl_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tl.values = true := by
  decide +kernel
theorem c254tr_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tr.values = true := by
  decide +kernel
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c254tl c254tr (by decide +kernel) c254tl_closed c254tr_closed
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 822369387
noncomputable def c255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33d3cf4fc10c04cc130f40cc0f30cc000000c03f00001
noncomputable def c255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f3c3fb3fe0ccc3f2c0f83323ff403203cb33e
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c255t⟩
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tl.values = true := by
  decide +kernel
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tr.values = true := by
  decide +kernel
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 825569387
noncomputable def c256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300cb03e0ccccc100000cc0004c3d
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c256t⟩
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  decide +kernel
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 806369467
noncomputable def c257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03230f80010003c0003f0c3d
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c257t⟩
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  decide +kernel
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 14851169487
noncomputable def c258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc03203cc0010003c0003f0c3d
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c258t⟩
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  decide +kernel
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 2063977207
noncomputable def c259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00c80ce03ccc3d00000010f040fd
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c259t⟩
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  decide +kernel
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 14895977207
noncomputable def c260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03203f80f30f04c3d0003c0000040fd
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c260t⟩
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  decide +kernel
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 774385427
noncomputable def c261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc3ce03cc0f233f4032033803d03f000100f00003003c0030f0c3d
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c261t⟩
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  decide +kernel
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 14879985207
noncomputable def c262tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc130f7cc1fc04cc13f07fc00007cc00000cc03f03c01
noncomputable def c262tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc80f200cb0320ccbcfd3ff7f3d0cf4f3d33f7ffd
noncomputable def c262tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c262tll c262tlr
noncomputable def c262trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff38c330f3b3ce3f3b0ce333b30ecfcb00e033bcce
noncomputable def c262trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f3fcfff30cfccf3f3cff330cccf3303cc3f3
noncomputable def c262tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c262trl c262trr
noncomputable def c262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c262tl c262tr
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c262t⟩
theorem c262tll_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tll.values = true := by
  decide +kernel
theorem c262tlr_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tlr.values = true := by
  decide +kernel
theorem c262tl_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c262tll c262tlr (by decide +kernel) c262tll_closed c262tlr_closed
theorem c262trl_closed : every (GhostNGram.checkLocal c262M c262S 1) c262trl.values = true := by
  decide +kernel
theorem c262trr_closed : every (GhostNGram.checkLocal c262M c262S 1) c262trr.values = true := by
  decide +kernel
theorem c262tr_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c262trl c262trr (by decide +kernel) c262trl_closed c262trr_closed
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c262tl c262tr (by decide +kernel) c262tl_closed c262tr_closed
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 806385427
noncomputable def c263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03203f80010003c0030f0c3d
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c263t⟩
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  decide +kernel
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 14895985207
noncomputable def c264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fe03ccc3d0003c000004032
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c264t⟩
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  decide +kernel
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 12294393207
noncomputable def c265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33f0f3033ff33ccccf3303cf00e30f403233040000007001f304333
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c265t⟩
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  decide +kernel
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 12326393207
noncomputable def c266tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc8c0f23cff4f03d3c3f4fffd300f43f010c30400010000330000cc04303d
noncomputable def c266tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c3fcf0033c030f03c3c30cf0cfcc00f30c3cc0c3333fc8c03e00ccc3ff3
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0x3300), c266t⟩
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tl.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tr.values = true := by
  decide +kernel
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 2) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 2127841327
noncomputable def c267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30323007c0100c800100030000033001
noncomputable def c267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf33cfcf3033c0f3303bc0ec0cf0f3
noncomputable def c267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c267tl c267tr
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c267t⟩
theorem c267tl_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tl.values = true := by
  decide +kernel
theorem c267tr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tr.values = true := by
  decide +kernel
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c267tl c267tr (by decide +kernel) c267tl_closed c267tr_closed
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 2127841527
noncomputable def c268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3203cbf01cc04f0100c8001c0070c000000c000f0301
noncomputable def c268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33fff3cfccff3c03c0f3c3cfcce3038ccec0cc3f3
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c268t⟩
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tl.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tr.values = true := by
  decide +kernel
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 3407889207
noncomputable def c269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032f00400d00cb00100030000004c01
noncomputable def c269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf33cfcf3033c0f3303bc0ec0cf0f3
noncomputable def c269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c269tl c269tr
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c269t⟩
theorem c269tl_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tl.values = true := by
  decide +kernel
theorem c269tr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tr.values = true := by
  decide +kernel
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c269tl c269tr (by decide +kernel) c269tl_closed c269tr_closed
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 3407969207
noncomputable def c270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3203c803d3c07f0100cb0010c070c000000c00007301
noncomputable def c270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33fff3cfccff3c03c0f3c3cfcce3038ccec0cc3f3
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c270t⟩
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tl.values = true := by
  decide +kernel
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tr.values = true := by
  decide +kernel
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 8527849207
noncomputable def c271tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc004f00fc00001f00030000030003003300
noncomputable def c271tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccb03230c83323037c0df00400dc034032
noncomputable def c271tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c271tll c271tlr
noncomputable def c271trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccccce3f3b033f038f0e33c8ff2303bf0e
noncomputable def c271trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cfcfcf00fc3cccf3f3cf30f
noncomputable def c271tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c271trl c271trr
noncomputable def c271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c271tl c271tr
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c271t⟩
theorem c271tll_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tll.values = true := by
  decide +kernel
theorem c271tlr_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tlr.values = true := by
  decide +kernel
theorem c271tl_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c271tll c271tlr (by decide +kernel) c271tll_closed c271tlr_closed
theorem c271trl_closed : every (GhostNGram.checkLocal c271M c271S 1) c271trl.values = true := by
  decide +kernel
theorem c271trr_closed : every (GhostNGram.checkLocal c271M c271S 1) c271trr.values = true := by
  decide +kernel
theorem c271tr_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c271trl c271trr (by decide +kernel) c271trl_closed c271trr_closed
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c271tl c271tr (by decide +kernel) c271tl_closed c271tr_closed
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 8527857207
noncomputable def c272tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc01f007f0000070010c033000000c00f000f00
noncomputable def c272tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323ccb03230c83323037c0dcc0400dc034032
noncomputable def c272tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c272tll c272tlr
noncomputable def c272trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033cccff0e3338fce303bc0e33c83f23fc8f0e
noncomputable def c272trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f30f033f0cf0fcf3f3c3cccf3f3cf00f
noncomputable def c272tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c272trl c272trr
noncomputable def c272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c272tl c272tr
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c272t⟩
theorem c272tll_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tll.values = true := by
  decide +kernel
theorem c272tlr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tlr.values = true := by
  decide +kernel
theorem c272tl_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c272tll c272tlr (by decide +kernel) c272tll_closed c272tlr_closed
theorem c272trl_closed : every (GhostNGram.checkLocal c272M c272S 1) c272trl.values = true := by
  decide +kernel
theorem c272trr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272trr.values = true := by
  decide +kernel
theorem c272tr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c272trl c272trr (by decide +kernel) c272trl_closed c272trr_closed
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c272tl c272tr (by decide +kernel) c272tl_closed c272tr_closed
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 8527865207
noncomputable def c273tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3007f0000070010c033000000c00f000f00
noncomputable def c273tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc8c320ccb332f034032003700d3037032
noncomputable def c273tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c273tll c273tlr
noncomputable def c273trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccfcec0cf3333c3bf0e3fc8c0ef038cce
noncomputable def c273trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3f00f33cfcf3cfcf30f
noncomputable def c273tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c273trl c273trr
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c273t⟩
theorem c273tll_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tll.values = true := by
  decide +kernel
theorem c273tlr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tlr.values = true := by
  decide +kernel
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c273tll c273tlr (by decide +kernel) c273tll_closed c273tlr_closed
theorem c273trl_closed : every (GhostNGram.checkLocal c273M c273S 1) c273trl.values = true := by
  decide +kernel
theorem c273trr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273trr.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c273trl c273trr (by decide +kernel) c273trl_closed c273trr_closed
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 8527873207
noncomputable def c274tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc01f007f0000070010c033000000c00f000f00
noncomputable def c274tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8332ccc8f3200cb032c034c0df034c32
noncomputable def c274tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c274tll c274tlr
noncomputable def c274trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccc033c0cc333fc38cce303bc0e3c38fce
noncomputable def c274trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cfcfcf00fc3cccf3f3cf30f
noncomputable def c274tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c274trl c274trr
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c274t⟩
theorem c274tll_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tll.values = true := by
  decide +kernel
theorem c274tlr_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tlr.values = true := by
  decide +kernel
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c274tll c274tlr (by decide +kernel) c274tll_closed c274tlr_closed
theorem c274trl_closed : every (GhostNGram.checkLocal c274M c274S 1) c274trl.values = true := by
  decide +kernel
theorem c274trr_closed : every (GhostNGram.checkLocal c274M c274S 1) c274trr.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c274trl c274trr (by decide +kernel) c274trl_closed c274trr_closed
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 8527889207
noncomputable def c275tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f2cf3cb3332030cb3c32cfcc80c0d000c83f00000003300000073032
noncomputable def c275tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3ccfcf003ccc0cf3333ccc3330ccc3c0ecffc8300e300cccf33
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c275t⟩
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tl.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tr.values = true := by
  decide +kernel
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 2) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 8527897207
noncomputable def c276tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3007f0000070010c033000000c00f000f00
noncomputable def c276tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc8c320ccb332f034032003700d3037032
noncomputable def c276tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c276tll c276tlr
noncomputable def c276trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccfcec0cf3333c3bf0e3fc8c0ef038cce
noncomputable def c276trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3f00f33cfcf3cfcf30f
noncomputable def c276tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c276trl c276trr
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c276t⟩
theorem c276tll_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tll.values = true := by
  decide +kernel
theorem c276tlr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tlr.values = true := by
  decide +kernel
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c276tll c276tlr (by decide +kernel) c276tll_closed c276tlr_closed
theorem c276trl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276trl.values = true := by
  decide +kernel
theorem c276trr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276trr.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c276trl c276trr (by decide +kernel) c276trl_closed c276trr_closed
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 8527905207
noncomputable def c277tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f2cf3cb3332030cb3c32cfcc80c0d000c83f00000003300000073032
noncomputable def c277tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3ccfcf003ccc0cf3333ccc3330ccc3c0ecffc8300e300cccf33
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c277t⟩
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tl.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tr.values = true := by
  decide +kernel
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 2) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 8527929207
noncomputable def c278tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3007f0000070010c033000000c00f000f00
noncomputable def c278tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc8c320ccb332f0f403200f703d30f7032
noncomputable def c278tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c278tll c278tlr
noncomputable def c278trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccfcec0cf3333c3bf0e3fc8c0ef038cce
noncomputable def c278trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3f00f33cfcf3cfcf30f
noncomputable def c278tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c278trl c278trr
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c278t⟩
theorem c278tll_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tll.values = true := by
  decide +kernel
theorem c278tlr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tlr.values = true := by
  decide +kernel
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c278tll c278tlr (by decide +kernel) c278tll_closed c278tlr_closed
theorem c278trl_closed : every (GhostNGram.checkLocal c278M c278S 1) c278trl.values = true := by
  decide +kernel
theorem c278trr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278trr.values = true := by
  decide +kernel
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c278trl c278trr (by decide +kernel) c278trl_closed c278trr_closed
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part018

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part018
noncomputable def c279M : Machine 4 := unpackMachine4 8527937207
noncomputable def c279tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf004f01000700130073003c03c000000c000c03f00
noncomputable def c279tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c8cf20ccb3323cc8032c0c8c3d00f703df0f4c32
noncomputable def c279tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c279tll c279tlr
noncomputable def c279trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcccc0f33f3bfcec0cff0e333bc0e3fc8c0e3c3bcce
noncomputable def c279trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f30f033f0cf3fcfff333cfcf3cfcf00f
noncomputable def c279tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c279trl c279trr
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c279t⟩
theorem c279tll_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tll.values = true := by
  decide +kernel
theorem c279tlr_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tlr.values = true := by
  decide +kernel
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c279tll c279tlr (by decide +kernel) c279tll_closed c279tlr_closed
theorem c279trl_closed : every (GhostNGram.checkLocal c279M c279S 1) c279trl.values = true := by
  decide +kernel
theorem c279trr_closed : every (GhostNGram.checkLocal c279M c279S 1) c279trr.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c279trl c279trr (by decide +kernel) c279trl_closed c279trr_closed
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 8527945207
noncomputable def c280tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc83332330f40032cc0c80001030043300000000300ccc000c3d
noncomputable def c280tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333ccccf033ccccf33033cc033003cc330e0c03b300eccc38c0f3
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c280t⟩
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tl.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tr.values = true := by
  decide +kernel
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 2) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 8527969207
noncomputable def c281tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f4000100c04003d0cc003f000000030000f00000c0
noncomputable def c281tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf2003cb30f2033cb3332cc0c80c32cf0cb3f32
noncomputable def c281tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c281tll c281tlr
noncomputable def c281trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf33300cccc3330ccc30cecffc8300e0f0383cce
noncomputable def c281trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcf3033ccccf30f3cc30f00fccc00f3303ccf0f
noncomputable def c281tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c281trl c281trr
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c281t⟩
theorem c281tll_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tll.values = true := by
  decide +kernel
theorem c281tlr_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tlr.values = true := by
  decide +kernel
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c281tll c281tlr (by decide +kernel) c281tll_closed c281tlr_closed
theorem c281trl_closed : every (GhostNGram.checkLocal c281M c281S 2) c281trl.values = true := by
  decide +kernel
theorem c281trr_closed : every (GhostNGram.checkLocal c281M c281S 2) c281trr.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c281trl c281trr (by decide +kernel) c281trl_closed c281trr_closed
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 2) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 8527977207
noncomputable def c282tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x1cc00f00fc03c0000030003000300
noncomputable def c282tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf07cc10f070c13007c010304cc1
noncomputable def c282tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c282tlll c282tllr
noncomputable def c282tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40fdc3f4c3dff0403dc0f7c3d
noncomputable def c282tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccb03230cbffd0ff73fd3ff4032
noncomputable def c282tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c282tlrl c282tlrr
noncomputable def c282tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c282tll c282tlr
noncomputable def c282trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc38c0ef03800e3cc8cf23fcb00e
noncomputable def c282trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f383cecf3b0ce3c3bf0e0338cce
noncomputable def c282trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c282trll c282trlr
noncomputable def c282trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccf3f3cc0f3c0cc333cccf0f3
noncomputable def c282trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f30f003f00f0c3c0cf
noncomputable def c282trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c282trrl c282trrr
noncomputable def c282tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c282trl c282trr
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c282t⟩
theorem c282tlll_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tlll.values = true := by
  decide +kernel
theorem c282tllr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tllr.values = true := by
  decide +kernel
theorem c282tll_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c282tlll c282tllr (by decide +kernel) c282tlll_closed c282tllr_closed
theorem c282tlrl_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tlrl.values = true := by
  decide +kernel
theorem c282tlrr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tlrr.values = true := by
  decide +kernel
theorem c282tlr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c282tlrl c282tlrr (by decide +kernel) c282tlrl_closed c282tlrr_closed
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c282tll c282tlr (by decide +kernel) c282tll_closed c282tlr_closed
theorem c282trll_closed : every (GhostNGram.checkLocal c282M c282S 1) c282trll.values = true := by
  decide +kernel
theorem c282trlr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282trlr.values = true := by
  decide +kernel
theorem c282trl_closed : every (GhostNGram.checkLocal c282M c282S 1) c282trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c282trll c282trlr (by decide +kernel) c282trll_closed c282trlr_closed
theorem c282trrl_closed : every (GhostNGram.checkLocal c282M c282S 1) c282trrl.values = true := by
  decide +kernel
theorem c282trrr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282trrr.values = true := by
  decide +kernel
theorem c282trr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c282trrl c282trrr (by decide +kernel) c282trrl_closed c282trrr_closed
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c282trl c282trr (by decide +kernel) c282trl_closed c282trr_closed
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 8527985207
noncomputable def c283tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3200004003d030f433000000030000f0003f00
noncomputable def c283tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfcb30f2cf3cb3f32030cb3c32cccc800f2
noncomputable def c283tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c283tll c283tlr
noncomputable def c283trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3330ccc33333ccc3cce0c0383c0e0c338c033
noncomputable def c283trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f3ccccf30f3ccf0f3003ccc0f30c3cc0cf
noncomputable def c283tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c283trl c283trr
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c283t⟩
theorem c283tll_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tll.values = true := by
  decide +kernel
theorem c283tlr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tlr.values = true := by
  decide +kernel
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c283tll c283tlr (by decide +kernel) c283tll_closed c283tlr_closed
theorem c283trl_closed : every (GhostNGram.checkLocal c283M c283S 2) c283trl.values = true := by
  decide +kernel
theorem c283trr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283trr.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c283trl c283trr (by decide +kernel) c283trl_closed c283trr_closed
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 2) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 8527993207
noncomputable def c284tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f2cf3cb3332030cb3c32cfcc80c3d000c83f00000003300000073032
noncomputable def c284tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3ccfcf003ccc0cf3333ccc3330ccc3c0ecffc8300e300cccf33
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c284t⟩
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tl.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tr.values = true := by
  decide +kernel
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 2) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 9807841207
noncomputable def c285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0e03cb0f2c0cbf0100c8c32cc07c010c0700100000013004f01
noncomputable def c285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cfffcf3f33fcf00ff3cf0f333cf033333bcce03cc3f3
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c285t⟩
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tl.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tr.values = true := by
  decide +kernel
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 21327849207
noncomputable def c286tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x73c03f03fc03303cc000000c0c3003c0
noncomputable def c286tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32cc34f0dfc37f010c073013c0430d
noncomputable def c286tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c286tll c286tlr
noncomputable def c286trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcce3f3bfcecfc8c0e03cb0f20fc8cce
noncomputable def c286trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0fc0ffc3fcff3c3cc3f3cfcfff3
noncomputable def c286tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c286trl c286trr
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c286t⟩
theorem c286tll_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tll.values = true := by
  decide +kernel
theorem c286tlr_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tlr.values = true := by
  decide +kernel
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c286tll c286tlr (by decide +kernel) c286tll_closed c286tlr_closed
theorem c286trl_closed : every (GhostNGram.checkLocal c286M c286S 1) c286trl.values = true := by
  decide +kernel
theorem c286trr_closed : every (GhostNGram.checkLocal c286M c286S 1) c286trr.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c286trl c286trr (by decide +kernel) c286trl_closed c286trr_closed
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 21327857207
noncomputable def c287tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0043013f03fc00007cc00f030c000000c033033c0
noncomputable def c287tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc8c32cc34f0dfc343c1cf040c13c07f01c30430d
noncomputable def c287tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c287tll c287tlr
noncomputable def c287trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff38033f3383ce3f38c0e033b3f2c3c83f20038cce
noncomputable def c287trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0fc0ffc3fcff3ffcc3f303cf0f3cfcc03f
noncomputable def c287tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c287trl c287trr
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c287t⟩
theorem c287tll_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tll.values = true := by
  decide +kernel
theorem c287tlr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tlr.values = true := by
  decide +kernel
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c287tll c287tlr (by decide +kernel) c287tll_closed c287tlr_closed
theorem c287trl_closed : every (GhostNGram.checkLocal c287M c287S 1) c287trl.values = true := by
  decide +kernel
theorem c287trr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287trr.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c287trl c287trr (by decide +kernel) c287trl_closed c287trr_closed
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 21327865207
noncomputable def c288tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30013f03fc000043c00000cc0f3033c0
noncomputable def c288tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc323c37f0d00c830dcc04f01fc0730d
noncomputable def c288tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c288tll c288tlr
noncomputable def c288trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033f338fceff38c0ec3c83f2cfc8cce
noncomputable def c288trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0fc0ffc3fcff3c3cc3f3cfcfff3
noncomputable def c288tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c288trl c288trr
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c288t⟩
theorem c288tll_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tll.values = true := by
  decide +kernel
theorem c288tlr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tlr.values = true := by
  decide +kernel
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c288tll c288tlr (by decide +kernel) c288tll_closed c288tlr_closed
theorem c288trl_closed : every (GhostNGram.checkLocal c288M c288S 1) c288trl.values = true := by
  decide +kernel
theorem c288trr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288trr.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c288trl c288trr (by decide +kernel) c288trl_closed c288trr_closed
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 21327873207
noncomputable def c289tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30013f03fc000043c00000cc0f3033c0
noncomputable def c289tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc323c37f0d00c830dcc04f01fc0730d
noncomputable def c289tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c289tll c289tlr
noncomputable def c289trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033f338fceff38c0ec3c83f2cfc8cce
noncomputable def c289trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0fc0ffc3fcff3c3cc3f3cfcfff3
noncomputable def c289tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c289trl c289trr
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c289t⟩
theorem c289tll_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tll.values = true := by
  decide +kernel
theorem c289tlr_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tlr.values = true := by
  decide +kernel
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c289tll c289tlr (by decide +kernel) c289tll_closed c289tlr_closed
theorem c289trl_closed : every (GhostNGram.checkLocal c289M c289S 1) c289trl.values = true := by
  decide +kernel
theorem c289trr_closed : every (GhostNGram.checkLocal c289M c289S 1) c289trr.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c289trl c289trr (by decide +kernel) c289trl_closed c289trr_closed
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 21327889207
noncomputable def c290tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c32cfcc80032cc0c80c320ff000001000000c000cf000f0d
noncomputable def c290tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffc00f3303fcccff300cccc33cffc8300e0f038cf33
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c290t⟩
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tl.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tr.values = true := by
  decide +kernel
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 2) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 21327897207
noncomputable def c291tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc04f01f0070013004301ff033c03f03cc00000cc00f00001
noncomputable def c291tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc8f3230c8032c0c83323c3430dcc34c0d003700df037f0d
noncomputable def c291tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c291tll c291tlr
noncomputable def c291trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff3b033f33bf0e3338fcef038ff230383f2c3c8cf2cfc8f0e
noncomputable def c291trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03ff03fccff0ff3fcc3f3cfcccf303cf0f3f3cfff3
noncomputable def c291tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c291trl c291trr
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c291t⟩
theorem c291tll_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tll.values = true := by
  decide +kernel
theorem c291tlr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tlr.values = true := by
  decide +kernel
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c291tll c291tlr (by decide +kernel) c291tll_closed c291tlr_closed
theorem c291trl_closed : every (GhostNGram.checkLocal c291M c291S 1) c291trl.values = true := by
  decide +kernel
theorem c291trr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291trr.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c291trl c291trr (by decide +kernel) c291trl_closed c291trr_closed
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 21327905207
noncomputable def c292tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfccb3032030cb3c32000040f0d0000033c00ff000032
noncomputable def c292tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffc00f3303fcccff300cccc33cffc8300e0f038cf33
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c292t⟩
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tl.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tr.values = true := by
  decide +kernel
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 2) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 21327913207
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3203c340032cc0c800010000003c00cf000f01
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccff03fccc0ff033fc0c330c03833ce300cc00f3
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 2) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 2) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 2) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 21327929207
noncomputable def c294tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30013f03fc000043c00000cc0f3033c0
noncomputable def c294tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc323cf7f3d00c833dcc04f01fc0733d
noncomputable def c294tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c294tll c294tlr
noncomputable def c294trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033f338fceff38c0ec3c83f2cfc8cce
noncomputable def c294trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0fc0ffc3fcff3c3cc3f3cfcfff3
noncomputable def c294tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c294trl c294trr
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c294t⟩
theorem c294tll_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tll.values = true := by
  decide +kernel
theorem c294tlr_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tlr.values = true := by
  decide +kernel
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c294tll c294tlr (by decide +kernel) c294tll_closed c294tlr_closed
theorem c294trl_closed : every (GhostNGram.checkLocal c294M c294S 1) c294trl.values = true := by
  decide +kernel
theorem c294trr_closed : every (GhostNGram.checkLocal c294M c294S 1) c294trr.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c294trl c294trr (by decide +kernel) c294trl_closed c294trr_closed
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 21327937207
noncomputable def c295tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0043013f03fc00007cc00f030c000000c033033c0
noncomputable def c295tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc8c32ccf4f3dfcf4fc1ff04cc13c07f01f30433d
noncomputable def c295tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c295tll c295tlr
noncomputable def c295trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff38033f33b3ce3f38c0ec33b3f2c3c83f2c038cce
noncomputable def c295trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0fc0ffc3fcff3ffcc3f303cf0f3cfcc03f
noncomputable def c295tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c295trl c295trr
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c295t⟩
theorem c295tll_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tll.values = true := by
  decide +kernel
theorem c295tlr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tlr.values = true := by
  decide +kernel
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c295tll c295tlr (by decide +kernel) c295tll_closed c295tlr_closed
theorem c295trl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295trl.values = true := by
  decide +kernel
theorem c295trr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295trr.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c295trl c295trr (by decide +kernel) c295trl_closed c295trr_closed
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 21327945207
noncomputable def c296tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f20cfc80f3d000cb30320ff0000010000033c003f000f01
noncomputable def c296tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff33ffc0ff3303fcc3ff0ff38c0330ffc8300e0cf3800f3
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c296t⟩
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tl.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tr.values = true := by
  decide +kernel
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 2) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 21327953207
noncomputable def c297tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc07fc000070010f033c00000cc0f300fc0
noncomputable def c297tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c803230c80f2ccf4f3d3c07f010cf7f3d
noncomputable def c297tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c297tll c297tlr
noncomputable def c297trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cffcec0cc0f3333bccecfc8c0ef038fce
noncomputable def c297trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0fc0ffc3fcff3f3cc3f3cfcfff3
noncomputable def c297tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c297trl c297trr
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c297t⟩
theorem c297tll_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tll.values = true := by
  decide +kernel
theorem c297tlr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tlr.values = true := by
  decide +kernel
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c297tll c297tlr (by decide +kernel) c297tll_closed c297tlr_closed
theorem c297trl_closed : every (GhostNGram.checkLocal c297M c297S 1) c297trl.values = true := by
  decide +kernel
theorem c297trr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297trr.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c297trl c297trr (by decide +kernel) c297trl_closed c297trr_closed
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 21327969207
noncomputable def c298tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x32cc0c8030100cf40f3d0f30033c00000030c0033000001
noncomputable def c298tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf3f303fc03f3300fcc33f0f338c033033c8300e0c33800f3
noncomputable def c298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c298tl c298tr
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c298t⟩
theorem c298tl_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tl.values = true := by
  decide +kernel
theorem c298tr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tr.values = true := by
  decide +kernel
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 2) c298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c298tl c298tr (by decide +kernel) c298tl_closed c298tr_closed
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 21327977207
noncomputable def c299tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc00f033c03f00cc000000c0c303cc0
noncomputable def c299tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c13304f01c004301cc07f01
noncomputable def c299tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c299tlll c299tllr
noncomputable def c299tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd3cf7f3d03f433dcf04fc1ff0733d
noncomputable def c299tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc803230c8ffdf3f43fdcff7ffd
noncomputable def c299tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c299tlrl c299tlrr
noncomputable def c299tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c299tll c299tlr
noncomputable def c299trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e3fc800ec0383f203cb0f233cb3f2
noncomputable def c299trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcef3383cecf3b0cecc38f0e0338cce
noncomputable def c299trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c299trll c299trlr
noncomputable def c299trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3c3cc3f3cfcf33300cf0330ccc0f3
noncomputable def c299trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff33f00ff03f0cfc0ff
noncomputable def c299trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c299trrl c299trrr
noncomputable def c299tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c299trl c299trr
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c299t⟩
theorem c299tlll_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tlll.values = true := by
  decide +kernel
theorem c299tllr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tllr.values = true := by
  decide +kernel
theorem c299tll_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c299tlll c299tllr (by decide +kernel) c299tlll_closed c299tllr_closed
theorem c299tlrl_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tlrl.values = true := by
  decide +kernel
theorem c299tlrr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tlrr.values = true := by
  decide +kernel
theorem c299tlr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c299tlrl c299tlrr (by decide +kernel) c299tlrl_closed c299tlrr_closed
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c299tll c299tlr (by decide +kernel) c299tll_closed c299tlr_closed
theorem c299trll_closed : every (GhostNGram.checkLocal c299M c299S 1) c299trll.values = true := by
  decide +kernel
theorem c299trlr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299trlr.values = true := by
  decide +kernel
theorem c299trl_closed : every (GhostNGram.checkLocal c299M c299S 1) c299trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c299trll c299trlr (by decide +kernel) c299trll_closed c299trlr_closed
theorem c299trrl_closed : every (GhostNGram.checkLocal c299M c299S 1) c299trrl.values = true := by
  decide +kernel
theorem c299trrr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299trrr.values = true := by
  decide +kernel
theorem c299trr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c299trrl c299trrr (by decide +kernel) c299trrl_closed c299trrr_closed
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c299trl c299trr (by decide +kernel) c299trl_closed c299trr_closed
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 21327985207
noncomputable def c300tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c80f3d000cb30320cf0000010000030c00f300033d
noncomputable def c300tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ff300fcc33f33cfc00f30c3383cce300cc03f3
noncomputable def c300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c300tl c300tr
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c300t⟩
theorem c300tl_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tl.values = true := by
  decide +kernel
theorem c300tr_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tr.values = true := by
  decide +kernel
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 2) c300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c300tl c300tr (by decide +kernel) c300tl_closed c300tr_closed
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 21327993207
noncomputable def c301tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2607edb6d53981fb6db502600adb6d539802b6db5ce600adb6d530680fdb78cc1a03f6de13068015b780000000040000780fdb48cc1a0056de00000002201
noncomputable def c301tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x49fb686e02727eda1b809c82b686e4e720ada1bb39c82b686e00080001628007800092e00007edb6f5f2480003826f920000e0b3068000f56
noncomputable def c301tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3545528757685) c301tll c301tlr
noncomputable def c301trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x20df0007ea700135b6f30c000000b793837c0002a7c0f90007ea703e4000120e0df0000483ce727eda1b93068007f76cc1a001fdd800076db483
noncomputable def c301trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x139800fd6dbce6003f5b6d39800156dbce600055b6c09800fd6db0273db6f30d39cf6dbcc34e735b6f30f39cd6dbcc30013db6f30f39cf6dbcc3
noncomputable def c301tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42101226691) c301trl c301trr
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1347713460334) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x7e9fb6056c00540038000), (unpackWindows 13 3 5 0x41bece729ce409c81f2ce609cc0098000fcc1a98340048000), c301t⟩
theorem c301tll_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tll.values = true := by
  decide +kernel
theorem c301tlr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tlr.values = true := by
  decide +kernel
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3545528757685) c301tll c301tlr (by decide +kernel) c301tll_closed c301tlr_closed
theorem c301trl_closed : every (GhostNGram.checkLocal c301M c301S 2) c301trl.values = true := by
  decide +kernel
theorem c301trr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301trr.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42101226691) c301trl c301trr (by decide +kernel) c301trl_closed c301trr_closed
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 2) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1347713460334) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 22607841207
noncomputable def c302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb3c13f0403203070c10000001c0043c1
noncomputable def c302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff0f300fc0ff00cf03330380cec3380f3
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c302t⟩
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tl.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tr.values = true := by
  decide +kernel
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 8534241487
noncomputable def c303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x323cf3f3c0007c3c000003c30f033c
noncomputable def c303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf33cfcf3333fc33303bc0e30cc0f3
noncomputable def c303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c303tl c303tr
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c303t⟩
theorem c303tl_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tl.values = true := by
  decide +kernel
theorem c303tr_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tr.values = true := by
  decide +kernel
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c303tl c303tr (by decide +kernel) c303tl_closed c303tr_closed
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 11094241487
noncomputable def c304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c8332fcc8032000003c0007c32
noncomputable def c304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c0f3333cc33303830e3c38f33
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c304t⟩
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tl.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tr.values = true := by
  decide +kernel
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 21334241487
noncomputable def c305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc0e30cc0f30004032000003c0ff3c32
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c305t⟩
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  decide +kernel
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 23894241487
noncomputable def c306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2f0c8332fcc8001000030000f0032
noncomputable def c306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0f333fcc333038f0e0f38f33
noncomputable def c306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c306tl c306tr
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c306t⟩
theorem c306tl_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tl.values = true := by
  decide +kernel
theorem c306tr_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tr.values = true := by
  decide +kernel
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c306tl c306tr (by decide +kernel) c306tl_closed c306tr_closed
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 11110273207
noncomputable def c307tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3320ccc800320cc37330dcc0c800010c034f0c000000f0003f303300d
noncomputable def c307tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333ccccf033ccccf33033cc033003cc333e0c0fb303ecccf8c0f3
noncomputable def c307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c307tl c307tr
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c307t⟩
theorem c307tl_closed : every (GhostNGram.checkLocal c307M c307S 2) c307tl.values = true := by
  decide +kernel
theorem c307tr_closed : every (GhostNGram.checkLocal c307M c307S 2) c307tr.values = true := by
  decide +kernel
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 2) c307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c307tl c307tr (by decide +kernel) c307tl_closed c307tr_closed
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 870289367
noncomputable def c308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03230f80010003c000030c0d
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c308t⟩
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  decide +kernel
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 870289567
noncomputable def c309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f303c8c3e33f8001303403c0003c00f0f0032
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c309t⟩
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  decide +kernel
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 870289587
noncomputable def c310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03230f80010003c0000f0c0d
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c310t⟩
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  decide +kernel
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 870305207
noncomputable def c311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc03200f8c3e000400d0000c00f000c0d
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c311t⟩
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  decide +kernel
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 2150313207
noncomputable def c312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3e03ccc0d0003c000004032
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c312t⟩
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  decide +kernel
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 8550313207
noncomputable def c313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3e03ccc0d0003c000004032
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c313t⟩
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  decide +kernel
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 9830313207
noncomputable def c314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3e03ccc0d0003c000004032
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c314t⟩
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  decide +kernel
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 11110313207
noncomputable def c315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3e03ccc0d0003c000004032
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c315t⟩
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  decide +kernel
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 25190313207
noncomputable def c316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3e03ccc0d0003c000004032
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c316t⟩
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  decide +kernel
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 11110345207
noncomputable def c317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32f0c833d0004c3d3cf7cc03f03f000003c003303fc0
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf3cf80f3333fff230fbcf2fcc8cf23fc833e
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c317t⟩
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tl.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 9830353207
noncomputable def c318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320cf4f3dfcf4c3d0003c000007c3d
noncomputable def c318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fcf3333c0f330fbc3ef0cccf3
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c318t⟩
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tl.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tr.values = true := by
  decide +kernel
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 11110353207
noncomputable def c319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3d00cbc3d0cf4f3df3000010003c003300c3d
noncomputable def c319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33c0f333cfcf33cfbf3e30fbc3e0cfbc33
noncomputable def c319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c319tl c319tr
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c319t⟩
theorem c319tl_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tl.values = true := by
  decide +kernel
theorem c319tr_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tr.values = true := by
  decide +kernel
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c319tl c319tr (by decide +kernel) c319tl_closed c319tr_closed
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 22630353207
noncomputable def c320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03cccff30f8032f0cbc333ff7c3d0ff40010003c0030f7ffd
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c320t⟩
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  decide +kernel
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 870369367
noncomputable def c321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e03cc3323cf403230f80cc0007f000003c00f300c3d
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c321t⟩
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  decide +kernel
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 870369467
noncomputable def c322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03230f80010003c0003f0c3d
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c322t⟩
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  decide +kernel
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 870369567
noncomputable def c323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ff80f330f80320fc8cfe0007cfcfff3c3c0003c0003f0c3d
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c323t⟩
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  decide +kernel
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 870385227
noncomputable def c324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4c01f004c3d3033c0c0003000f000001
noncomputable def c324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f3f80f333cc0fec0c8c3ef0f8cfe
noncomputable def c324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c324tl c324tr
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c324t⟩
theorem c324tl_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tl.values = true := by
  decide +kernel
theorem c324tr_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tr.values = true := by
  decide +kernel
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c324tl c324tr (by decide +kernel) c324tl_closed c324tr_closed
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 870385247
noncomputable def c325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f330f80fec3fb00130f4c0c0003c000004032
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c325t⟩
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  decide +kernel
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 870385267
noncomputable def c326tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8c3df0f7c0c0003c003030001
noncomputable def c326tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc0f333cccfe30fbc3e03fbcfe
noncomputable def c326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c326tl c326tr
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c326t⟩
theorem c326tl_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tl.values = true := by
  decide +kernel
theorem c326tr_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tr.values = true := by
  decide +kernel
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c326tl c326tr (by decide +kernel) c326tl_closed c326tr_closed
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 870385327
noncomputable def c327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc03230f80fe30300010003c000030c3d
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c327t⟩
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  decide +kernel
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 870385347
noncomputable def c328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f303f80f230f8cfe30f400100f4c0c0003c00f030032
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c328t⟩
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  decide +kernel
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 870385367
noncomputable def c329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcccfe03ccc3e03c803e03f8c3d000403d30300003003c00f030032
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c329t⟩
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  decide +kernel
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 870385427
noncomputable def c330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300c8c3e03f80010003c0030f0c3d
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c330t⟩
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  decide +kernel
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 870385447
noncomputable def c331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32f004c3df0f7c3c0003c0030f0001
noncomputable def c331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc0f333cccfe30fbc3e03fbcfe
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c331t⟩
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tl.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tr.values = true := by
  decide +kernel
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 870385527
noncomputable def c332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc30f3c3c0003c000f000fc
noncomputable def c332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcc0fe33f8ffe03c83f20c04c3d00c8c3e
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c332t⟩
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tl.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tr.values = true := by
  decide +kernel
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 870385547
noncomputable def c333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d03f4ffcfff0001f0f0cfc0003c0030f3cfc
noncomputable def c333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcccfe0ff8ffe0fc8c3e0ff4ffd00c80fe
noncomputable def c333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c333tl c333tr
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c333t⟩
theorem c333tl_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tl.values = true := by
  decide +kernel
theorem c333tr_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tr.values = true := by
  decide +kernel
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c333tl c333tr (by decide +kernel) c333tl_closed c333tr_closed
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 870385567
noncomputable def c334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300c8c3e03f80010003c0030f0c3d
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c334t⟩
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  decide +kernel
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 8550393207
noncomputable def c335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf30f80320cc8f3e30f7cc000043000003c00fc00f3d
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c335t⟩
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  decide +kernel
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 11110393207
noncomputable def c336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3033cc3e00c83323cf800130f7f000003c00f300f3d
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c336t⟩
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  decide +kernel
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 3436689207
noncomputable def c337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333fc3230f80f3003700d0000c000004032
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c337t⟩
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  decide +kernel
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 8556641227
noncomputable def c338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcbc320c04f01fc04f0cfc330c000000c00c30001
noncomputable def c338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33c3f33fcfff333fbcfec3c8c3ef0f80f3
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c338t⟩
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tl.values = true := by
  decide +kernel
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tr.values = true := by
  decide +kernel
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 8556641247
noncomputable def c339tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30323c0c800c100f04003203c30000100000030000c300c01
noncomputable def c339tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3c0cf30033c30cf0ccf800fe3c3c8003e0c0f800f3
noncomputable def c339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c339tl c339tr
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 2 3 2 0xc0), c339t⟩
theorem c339tl_closed : every (GhostNGram.checkLocal c339M c339S 2) c339tl.values = true := by
  decide +kernel
theorem c339tr_closed : every (GhostNGram.checkLocal c339M c339S 2) c339tr.values = true := by
  decide +kernel
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 2) c339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c339tl c339tr (by decide +kernel) c339tl_closed c339tr_closed
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 8556641267
noncomputable def c340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f200cbc3203cbf0c000030c3c30001
noncomputable def c340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf3fcfff3333c0f3f0f8cfef3f83f3
noncomputable def c340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c340tl c340tr
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c340t⟩
theorem c340tl_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tl.values = true := by
  decide +kernel
theorem c340tr_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tr.values = true := by
  decide +kernel
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c340tl c340tr (by decide +kernel) c340tl_closed c340tr_closed
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 8556641287
noncomputable def c341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333cc3e03cc032000030c0007c32
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c341t⟩
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  decide +kernel
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 8556641327
noncomputable def c342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf3cfbff230f80f3fccbc320cc8001000030c00cbcf2
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c342t⟩
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  decide +kernel
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 8556641347
noncomputable def c343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf3cfbff230f80f3fccbc320cc8001000030c00cbcf2
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c343t⟩
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  decide +kernel
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 8556641367
noncomputable def c344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf3cfbff230f80f3fccbc320cc8001000030c00cbcf2
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c344t⟩
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  decide +kernel
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 8556641387
noncomputable def c345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3230cbc320cc800100003000c30032
noncomputable def c345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf03cc0cf333cf3ef3cbff230f8033
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c345t⟩
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tl.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tr.values = true := by
  decide +kernel
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 8556641467
noncomputable def c346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2f0c8332fcc800100003000cf0032
noncomputable def c346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3cf3e3fcbff230f80f3
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c346t⟩
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tl.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tr.values = true := by
  decide +kernel
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 8556641487
noncomputable def c347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf33cfc3e03cfcf3f0c800100c8f3c000033cfcf0c3e
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c347t⟩
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  decide +kernel
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 8556641527
noncomputable def c348tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcfcf00fc33f033c00000c00f00f3c
noncomputable def c348tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccbc320cc83013ff3ffc0004032
noncomputable def c348tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c348tll c348tlr
noncomputable def c348trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8f3efcf8c3ef3c83f2ffcbc3e
noncomputable def c348trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3c3f33ffbffe03ccccf
noncomputable def c348tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c348trl c348trr
noncomputable def c348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c348tl c348tr
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c348t⟩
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
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c348trl c348trr (by decide +kernel) c348trl_closed c348trr_closed
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c348tl c348tr (by decide +kernel) c348tl_closed c348tr_closed
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 8556641547
noncomputable def c349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc8cf2f0c83323cc80c100c833c00003000004c32
noncomputable def c349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c0f3033cccf30f833e3fcbff200f8f3e
noncomputable def c349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c349tl c349tr
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c349t⟩
theorem c349tl_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tl.values = true := by
  decide +kernel
theorem c349tr_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tr.values = true := by
  decide +kernel
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c349tl c349tr (by decide +kernel) c349tl_closed c349tr_closed
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 8556641567
noncomputable def c350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff230f80f20ccbf32f3c800100c8f3c000033cfcf3c32
noncomputable def c350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccf03cc3f3f33fcfe3ff80fe3cfbf3e33fbffe
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c350t⟩
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tl.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tr.values = true := by
  decide +kernel
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 8556641587
noncomputable def c351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf3cfbff230f80f3fccbc320cc8001000033c00cbcf2
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c351t⟩
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  decide +kernel
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 9836689207
noncomputable def c352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf3cfbff230f80f3fccbc320cc830d000000100cbcf2
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c352t⟩
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  decide +kernel
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 14956641327
noncomputable def c353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffc3230f80f3f030001000000c3030032
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c353t⟩
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  decide +kernel
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 14956641527
noncomputable def c354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcbc32fff00010c07cfc0ff3c3c00003c033f0ffc
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffffe03cc3f333fbcfe0fc8c3ef0f8ffe
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c354t⟩
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tl.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 21356641227
noncomputable def c355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffc3230f80f30f30001000000c0330032
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c355t⟩
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  decide +kernel
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 21356641267
noncomputable def c356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff30f80fe03cc03200003cc0007c32
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c356t⟩
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  decide +kernel
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 21356641327
noncomputable def c357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff03cccff30fbcf2ffc8f3e0cc8032f0c83cc00003000007f32
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c357t⟩
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  decide +kernel
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 21356641367
noncomputable def c358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3cfbff230f80f3fccbc320cc800100003cc00cbcf2
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c358t⟩
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  decide +kernel
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 21356641387
noncomputable def c359tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x43cc3f33fcc0330ccc00000c00f03ccc
noncomputable def c359tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff233cbcf20fcbf3200cbc320cc80f2
noncomputable def c359tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c359tll c359tlr
noncomputable def c359trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f3f8ffefffbf3e30fbc3e3cf8cfe
noncomputable def c359trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffff3f0fcc33f3cfccff
noncomputable def c359tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c359trl c359trr
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c359t⟩
theorem c359tll_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tll.values = true := by
  decide +kernel
theorem c359tlr_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tlr.values = true := by
  decide +kernel
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c359tll c359tlr (by decide +kernel) c359tll_closed c359tlr_closed
theorem c359trl_closed : every (GhostNGram.checkLocal c359M c359S 1) c359trl.values = true := by
  decide +kernel
theorem c359trr_closed : every (GhostNGram.checkLocal c359M c359S 1) c359trr.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c359trl c359trr (by decide +kernel) c359trl_closed c359trr_closed
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 21356641467
noncomputable def c360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff3fbc3e33f80f3f0c800100c8ffc00003fcfff0c3e
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c360t⟩
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  decide +kernel
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 21356641487
noncomputable def c361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3e03cc03200003fc0007c32
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c361t⟩
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  decide +kernel
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 21356641527
noncomputable def c362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c830100cbc323ff3ffc00003c00ff0001
noncomputable def c362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0f30fcccfff3f8ffe30fbc3e33fbffe
noncomputable def c362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c362tl c362tr
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c362t⟩
theorem c362tl_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tl.values = true := by
  decide +kernel
theorem c362tr_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tr.values = true := by
  decide +kernel
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c362tl c362tr (by decide +kernel) c362tl_closed c362tr_closed
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 21356641567
noncomputable def c363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e00cbc320fcbffc00003fc3ff0001
noncomputable def c363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03cc3f333fcffe33fbcfe0ffbffe
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c363t⟩
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tl.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tr.values = true := by
  decide +kernel
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 21356641587
noncomputable def c364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc8c3e00cbc3203cbffc00043fc00003c03ff0301
noncomputable def c364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fffff80f333fbcfe3ff83f3
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c364t⟩
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tl.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tr.values = true := by
  decide +kernel
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 22636689207
noncomputable def c365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff03cccff30fbcf2ffc8f3e0cc8032f0c800100003000f37f32
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c365t⟩
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  decide +kernel
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 8559841227
noncomputable def c366tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c33c0c0c330c000030000300c0c
noncomputable def c366tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cbf0100c83010004c01f004f01
noncomputable def c366tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c366tll c366tlr
noncomputable def c366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc0f333cff3f3cc3f3ffcc0f3f3fbc33f0f80f2c3c8c3e33f8cf3
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c366t⟩
theorem c366tll_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tll.values = true := by
  decide +kernel
theorem c366tlr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tlr.values = true := by
  decide +kernel
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c366tll c366tlr (by decide +kernel) c366tll_closed c366tlr_closed
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tr.values = true := by
  decide +kernel
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 8559841247
noncomputable def c367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c100070010304f0c000030ccc33f0c
noncomputable def c367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf03cf0f3333cc33f0c803e30fbc33
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c367t⟩
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tl.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tr.values = true := by
  decide +kernel
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 8559841267
noncomputable def c368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f230fbc3200cb03203c8f0cfc33c0c0000c0c0c30001
noncomputable def c368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf3fcfff3f03ccf3f3cfc3333fbcfe03cc3f3
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c368t⟩
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tl.values = true := by
  decide +kernel
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tr.values = true := by
  decide +kernel
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 8559841287
noncomputable def c369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc3ccccff0cfc3230f80f3c007f0c000730c000030c3c30032
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c369t⟩
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  decide +kernel
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 8559841327
noncomputable def c370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3ef3cbff20cc8032f0cbf32fc3030c3c30c0c000000cf030001
noncomputable def c370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcffc3fff3f03cccf03cfc33fccfcfe3cfbf3efffbcf3
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c370t⟩
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tl.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tr.values = true := by
  decide +kernel
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 1) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 8559841367
noncomputable def c371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f803e30fbcf20ccbf32ffc8032fc300010c300003033c0c3c33c32
noncomputable def c371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3ff0fffcfc0f333c0f33ccff3330cff3ef3fbffef0cfcf3
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c371t⟩
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tl.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tr.values = true := by
  decide +kernel
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 8559841387
noncomputable def c372tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x10c30f0cfc30c0c00003000033c0c
noncomputable def c372tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef3cbff230f8f3230cbc320ccbf32
noncomputable def c372tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c372tll c372tlr
noncomputable def c372trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3fccc0f3f3cc033fcfbcfefffbc33
noncomputable def c372trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3c0cf303fc0ffc3cccf
noncomputable def c372tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c372trl c372trr
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c372t⟩
theorem c372tll_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tll.values = true := by
  decide +kernel
theorem c372tlr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tlr.values = true := by
  decide +kernel
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c372tll c372tlr (by decide +kernel) c372tll_closed c372tlr_closed
theorem c372trl_closed : every (GhostNGram.checkLocal c372M c372S 1) c372trl.values = true := by
  decide +kernel
theorem c372trr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372trr.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c372trl c372trr (by decide +kernel) c372trl_closed c372trr_closed
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 8559841447
noncomputable def c373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc100070013304f3c000033cccf3f3c
noncomputable def c373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf03cf0f3333cc33f0cb03e30fbc33
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c373t⟩
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tl.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tr.values = true := by
  decide +kernel
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 8559841467
noncomputable def c374tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x4f3cfcf3c3c000030030f033c
noncomputable def c374tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8ff2ffc8cf2f0c8332fccbcf2
noncomputable def c374tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c374tll c374tlr
noncomputable def c374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cccff03ff0ff33fcf3fccc0f3fff8f3efcfbcfef0cfff3
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c374t⟩
theorem c374tll_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tll.values = true := by
  decide +kernel
theorem c374tlr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tlr.values = true := by
  decide +kernel
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c374tll c374tlr (by decide +kernel) c374tll_closed c374tlr_closed
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tr.values = true := by
  decide +kernel
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 8559841487
noncomputable def c375t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff3ccccf03cfc3ef0cccf3f0c800100c8f3c000033cfcf0c3e
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c375t⟩
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  decide +kernel
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 8559841527
noncomputable def c376tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f0f3cfcf00fc30f3c3c00000c00f0033c
noncomputable def c376tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c8332fcc80f20c040323ff3ffc0007c32
noncomputable def c376tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c376tll c376tlr
noncomputable def c376trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfcfe3ffbffe3cfbf3effc8c3ef0f8cfe
noncomputable def c376trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcfffcfc0f03cfcf30fcff0f
noncomputable def c376tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c376trl c376trr
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c376t⟩
theorem c376tll_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tll.values = true := by
  decide +kernel
theorem c376tlr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tlr.values = true := by
  decide +kernel
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c376tll c376tlr (by decide +kernel) c376tll_closed c376tlr_closed
theorem c376trl_closed : every (GhostNGram.checkLocal c376M c376S 1) c376trl.values = true := by
  decide +kernel
theorem c376trr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376trr.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c376trl c376trr (by decide +kernel) c376trl_closed c376trr_closed
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 8559841567
noncomputable def c377tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x323cf3f3c0007c3c000003c30f033c
noncomputable def c377tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3e30fbc3e3cfbcf20ccbf3203cbff2
noncomputable def c377tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c377tll c377tlr
noncomputable def c377trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3fccc0f3f3cfffe33fbcfe3ffbc33
noncomputable def c377trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0f303fc0f3c3cccf
noncomputable def c377tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c377trl c377trr
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c377t⟩
theorem c377tll_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tll.values = true := by
  decide +kernel
theorem c377tlr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tlr.values = true := by
  decide +kernel
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c377tll c377tlr (by decide +kernel) c377tll_closed c377tlr_closed
theorem c377trl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377trl.values = true := by
  decide +kernel
theorem c377trr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377trr.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c377trl c377trr (by decide +kernel) c377trl_closed c377trr_closed
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 8559841587
noncomputable def c378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fbff230fbf32f0c8332f3c80013cf3f3cf0f00000c00c3c0cf0032
noncomputable def c378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcf033fc0ffc3cccff3cff3303cfffefcfbcfef0cfff3
noncomputable def c378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c378tl c378tr
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c378t⟩
theorem c378tl_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tl.values = true := by
  decide +kernel
theorem c378tr_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tr.values = true := by
  decide +kernel
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c378tl c378tr (by decide +kernel) c378tl_closed c378tr_closed
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 14959841327
noncomputable def c379t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30fbc3303cc00100c8c0c000000cf033c32
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c379t⟩
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  decide +kernel
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 14959841527
noncomputable def c380tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fffc000043ffcfcff00ffc3fff3f0fc0cff3f03c000000fc03c3f0f3fc
noncomputable def c380tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3ff3fffc0ff33c0cc00f33c3fc303e0cff803f2000cbf03203fc83ffe
noncomputable def c380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3841) c380tl c380tr
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c380t⟩
theorem c380tl_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tl.values = true := by
  decide +kernel
theorem c380tr_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tr.values = true := by
  decide +kernel
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 2) c380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3841) c380tl c380tr (by decide +kernel) c380tl_closed c380tr_closed
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 21359841227
noncomputable def c381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x1cf30fccff330cc000000c03303cc
noncomputable def c381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff0f333ffc3300cbc3230f80f3
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c381t⟩
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tl.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tr.values = true := by
  decide +kernel
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 21359841267
noncomputable def c382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32f0cbfcc00070010f333cc00000ccc330fcc
noncomputable def c382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ff0f330fccff30cfc3330f80fec3f80f3
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c382t⟩
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tl.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tr.values = true := by
  decide +kernel
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 21359841327
noncomputable def c383tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccc0c30f0cfc30c0c00003000033c0c
noncomputable def c383tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccbc320cc80010f30fccff30032
noncomputable def c383tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c383tll c383tlr
noncomputable def c383trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33f3fbffef0ccf3effc8c3ef0fbf3e
noncomputable def c383trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ff3cfff3f0fccff
noncomputable def c383tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c383trl c383trr
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c383t⟩
theorem c383tll_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tll.values = true := by
  decide +kernel
theorem c383tlr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tlr.values = true := by
  decide +kernel
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c383tll c383tlr (by decide +kernel) c383tll_closed c383tlr_closed
theorem c383trl_closed : every (GhostNGram.checkLocal c383M c383S 1) c383trl.values = true := by
  decide +kernel
theorem c383trr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383trr.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c383trl c383trr (by decide +kernel) c383trl_closed c383trr_closed
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 21359841367
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf8c3ef0fbcf20ccbf32ffc8032ff300010f300003333ccc3f33c32
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3fffcfc3f33ffcf303cccf3f0cff3ef3fbffefcccff3
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 21359841387
noncomputable def c385tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x10c043cc3f33fcc0330ccc00000c00f03ccc
noncomputable def c385tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f83f23fcbff203c8cf2f0c8332fccbcf2
noncomputable def c385tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c385tll c385tlr
noncomputable def c385trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3f3cfc330ccff33f3f8ffe3cfbf3e33fbffe
noncomputable def c385trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3cfff3fffcfc3f0cfccff
noncomputable def c385tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c385trl c385trr
noncomputable def c385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c385tl c385tr
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c385t⟩
theorem c385tll_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tll.values = true := by
  decide +kernel
theorem c385tlr_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tlr.values = true := by
  decide +kernel
theorem c385tl_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c385tll c385tlr (by decide +kernel) c385tll_closed c385tlr_closed
theorem c385trl_closed : every (GhostNGram.checkLocal c385M c385S 1) c385trl.values = true := by
  decide +kernel
theorem c385trr_closed : every (GhostNGram.checkLocal c385M c385S 1) c385trr.values = true := by
  decide +kernel
theorem c385tr_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c385trl c385trr (by decide +kernel) c385trl_closed c385trr_closed
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c385tl c385tr (by decide +kernel) c385tl_closed c385tr_closed
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 21359841467
noncomputable def c386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32fff000100c83fc0000cfcf3f0ffc
noncomputable def c386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc33f0f8cfef3f80f3
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c386t⟩
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tl.values = true := by
  decide +kernel
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tr.values = true := by
  decide +kernel
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 21359841487
noncomputable def c387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30fbc3303cc00100c8ffc00003fcfff3c32
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c387t⟩
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  decide +kernel
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 21359841527
noncomputable def c388tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32f0cbffc0004301f3f03fc00003c033f0ffc
noncomputable def c388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffc3f3f0fccff3ffbc330fc8c3e33f80f3
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c388t⟩
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tl.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tr.values = true := by
  decide +kernel
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 21359841567
noncomputable def c389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f230f800100cbc320ff0ffc0000cfcf3f3ffc
noncomputable def c389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcfff0cc0f30ff8ffefff83f3
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c389t⟩
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tl.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tr.values = true := by
  decide +kernel
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 21359841587
noncomputable def c390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c80f2000430100c83fc3ff0cfc00003c0f3f3ffc
noncomputable def c390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc0f30fccffe30f8cfef0cfc3f
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c390t⟩
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tl.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tr.values = true := by
  decide +kernel
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 886305427
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x4cfcf3f03fc30f3c3c0003c0003000fc
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc3e33f80f303c803e3037c0d00c8c3e
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 886385427
noncomputable def c392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff0001f3f03fc3ff3c3c03f03c00003c0030f0cfc
noncomputable def c392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f333fbcfe3ff83f230f803230f7c3d03c80fe
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c392t⟩
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tl.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tr.values = true := by
  decide +kernel
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 8566241487
noncomputable def c393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x403203f0cfcf3f033c3cf0c3c000003cf0f3f3c
noncomputable def c393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fcf3303fc0ff0cc0f330fbc3e30cccf3
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c393t⟩
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tl.values = true := by
  decide +kernel
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tr.values = true := by
  decide +kernel
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 8620641547
noncomputable def c394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3200c8c320cc8001000030000f00c1
noncomputable def c394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f033c0f33fc803e0cf8c0f
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c394t⟩
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tl.values = true := by
  decide +kernel
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tr.values = true := by
  decide +kernel
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 14979089367
noncomputable def c395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc03203cc0010003c000030c0d
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c395t⟩
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  decide +kernel
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 14982305207
noncomputable def c396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc00e03ccc0d0003c000004032
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c396t⟩
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  decide +kernel
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 14985505207
noncomputable def c397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc00e03ccc0d0003c000004032
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c397t⟩
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  decide +kernel
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 14988705207
noncomputable def c398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc00e03ccc0d0003c000004032
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c398t⟩
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  decide +kernel
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 14991905207
noncomputable def c399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ef034032003b0010003c000004c0d
noncomputable def c399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f3c3ccc33f038033c0cfc33
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c399t⟩
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tl.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tr.values = true := by
  decide +kernel
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 14998305207
noncomputable def c400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc00e03ccc0d0003c000004032
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c400t⟩
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  decide +kernel
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 15001505207
noncomputable def c401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc00e03ccc0d0003c000004032
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c401t⟩
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  decide +kernel
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 15004705207
noncomputable def c402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc00e03ccc0d0003c000004032
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c402t⟩
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  decide +kernel
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 15007905207
noncomputable def c403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xe3037c0d00c80010000c00f00000d
noncomputable def c403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30ffc33f03803330cc0f3
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c403t⟩
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tl.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tr.values = true := by
  decide +kernel
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 15014305207
noncomputable def c404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03200f80f3000400d0000c00f000c0d
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c404t⟩
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  decide +kernel
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 15017505207
noncomputable def c405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8c0df034c010003c000007c01
noncomputable def c405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcf330fc0f300f8c3ef0f8cf3
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c405t⟩
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tl.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tr.values = true := by
  decide +kernel
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 15023905207
noncomputable def c406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf330fcc3330fbc3ef0cfc0d00c80010003c00303403e
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c406t⟩
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  decide +kernel
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 15033505207
noncomputable def c407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00c803e03cc0c10003c000004c0d
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c407t⟩
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  decide +kernel
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 15039905207
noncomputable def c408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc03e03ccc0d0003c000004032
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c408t⟩
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  decide +kernel
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 14979169247
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3003dfcc04003d00c040001f0004f30100330f00cfc03000c000000f000f0303c0cc
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3fff0ff0c0fcf3f3fcfcf303ff03cfc0f2003cf0032cc0f40032003c803f3
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 2) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 2) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 2) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 14979169367
noncomputable def c410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfc3323cf403203cc0cc0007f000003c00f300c3d
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c410t⟩
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  decide +kernel
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 14979169447
noncomputable def c411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc03203cc0010003c0003f0c3d
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c411t⟩
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  decide +kernel
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 14985577207
noncomputable def c412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf330fc00e03f403203383c100f40010003c000304c3d
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c412t⟩
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  decide +kernel
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 14988777207
noncomputable def c413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf330fc03200380ce0f04c3d0003c0000040fd
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c413t⟩
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  decide +kernel
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 14991977207
noncomputable def c414tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfd00f04003d0c0f400010000030003c00000c1
noncomputable def c414tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303ffc0cc00f3000fc30330003800ce000ccf033
noncomputable def c414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c414tl c414tr
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c414t⟩
theorem c414tl_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tl.values = true := by
  decide +kernel
theorem c414tr_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tr.values = true := by
  decide +kernel
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 2) c414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c414tl c414tr (by decide +kernel) c414tl_closed c414tr_closed
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 14998377207
noncomputable def c415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc0f330fc33203f40320338c3d00043c1fc00000f000300f300f3d
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c415t⟩
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  decide +kernel
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 15004777207
noncomputable def c416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f03ccc3f0cc80fd00c80ce30f40010f07f000003c00f300f3d
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c416t⟩
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  decide +kernel
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 15017577207
noncomputable def c417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03203f80f30f04c3d0003c0000040fd
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c417t⟩
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 1) c417t.values = true := by
  decide +kernel
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 15023977207
noncomputable def c418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03203f80f30f04c3d0003c0000040fd
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c418t⟩
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  decide +kernel
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 14988785207
noncomputable def c419t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00380ce03ccc3d0003c000004032
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c419t⟩
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  decide +kernel
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 14998385207
noncomputable def c420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f03380320cc80f330f7cc000043000003c00fc00f3d
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c420t⟩
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  decide +kernel
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 15004785207
noncomputable def c421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfc0ce00c833203cc00130f7f000003c00f300f3d
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c421t⟩
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  decide +kernel
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 15017585207
noncomputable def c422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fe03ccc3d0003c000004032
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c422t⟩
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  decide +kernel
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 15023985207
noncomputable def c423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fe03ccc3d0003c000004032
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c423t⟩
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  decide +kernel
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 15033585207
noncomputable def c424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00c80fe03cc3c10003c000004c3d
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c424t⟩
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  decide +kernel
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 17558241327
noncomputable def c425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffc0e03ccc3f0004032000000c3033c32
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c425t⟩
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  decide +kernel
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 17558241367
noncomputable def c426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffc0e03ccc3f00cbc320000c0c000400e
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c426t⟩
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  decide +kernel
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 17558241527
noncomputable def c427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc80f200cbc320cc80fc0004c3c00003c03cf0301
noncomputable def c427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0fccc3f3cffcceff3bc0e0fcbff2fc380f3
noncomputable def c427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c427tl c427tr
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c427t⟩
theorem c427tl_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tl.values = true := by
  decide +kernel
theorem c427tr_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tr.values = true := by
  decide +kernel
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c427tl c427tr (by decide +kernel) c427tl_closed c427tr_closed
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 17558241567
noncomputable def c428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3200cbc320cc8f3c000030030f0001
noncomputable def c428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33ffccef03bf0e03380f3
noncomputable def c428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c428tl c428tr
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c428t⟩
theorem c428tl_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tl.values = true := by
  decide +kernel
theorem c428tr_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tr.values = true := by
  decide +kernel
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c428tl c428tr (by decide +kernel) c428tl_closed c428tr_closed
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 17590241327
noncomputable def c429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cbc320ccbf323f30001000030c3330032
noncomputable def c429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33ffffef0fbf3ef3f80f3
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c429t⟩
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tl.values = true := by
  decide +kernel
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tr.values = true := by
  decide +kernel
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 17590241367
noncomputable def c430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cbcf2f0c8332fcc80010c04ccc00000c03f30032
noncomputable def c430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0fccc3f3cffcfefff833effcbc3efcf80f3
noncomputable def c430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c430tl c430tr
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c430t⟩
theorem c430tl_closed : every (GhostNGram.checkLocal c430M c430S 1) c430tl.values = true := by
  decide +kernel
theorem c430tr_closed : every (GhostNGram.checkLocal c430M c430S 1) c430tr.values = true := by
  decide +kernel
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c430tl c430tr (by decide +kernel) c430tl_closed c430tr_closed
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 17590241527
noncomputable def c431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32000430100c83fc00003c033f0ffc
noncomputable def c431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fccc3f33ffffe0fcbc3ef3f80f3
noncomputable def c431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c431tl c431tr
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c431t⟩
theorem c431tl_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tl.values = true := by
  decide +kernel
theorem c431tr_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tr.values = true := by
  decide +kernel
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c431tl c431tr (by decide +kernel) c431tl_closed c431tr_closed
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 17590241567
noncomputable def c432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf20c04032f0c8ffc00003c033f0001
noncomputable def c432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fccc3f33ffffef0fbcfe0ff80f3
noncomputable def c432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c432tl c432tr
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c432t⟩
theorem c432tl_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tl.values = true := by
  decide +kernel
theorem c432tr_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tr.values = true := by
  decide +kernel
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c432tl c432tr (by decide +kernel) c432tl_closed c432tr_closed
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part018

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part018
noncomputable def c433M : Machine 4 := unpackMachine4 21420641267
noncomputable def c433tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3f30cfccccf30c3cc0cf300fcc00f3000ccc033303c00000003c030f0303cc
noncomputable def c433tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcb03f23c0c800320c0cbf0320fc070f0133c070001cff30000103c073f01
noncomputable def c433tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c433tll c433tlr
noncomputable def c433trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf00f3c0ffb30fe00ff8c3fe303f800fec03fb303e000f8303e3c0f830fe
noncomputable def c433trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333ff3cffcf0ff0c3ff30ff0cffc303f003fc3ff3c3fcccff3cffcf00ff
noncomputable def c433tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c433trl c433trr
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c433t⟩
theorem c433tll_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tll.values = true := by
  decide +kernel
theorem c433tlr_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tlr.values = true := by
  decide +kernel
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c433tll c433tlr (by decide +kernel) c433tll_closed c433tlr_closed
theorem c433trl_closed : every (GhostNGram.checkLocal c433M c433S 2) c433trl.values = true := by
  decide +kernel
theorem c433trr_closed : every (GhostNGram.checkLocal c433M c433S 2) c433trr.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c433trl c433trr (by decide +kernel) c433trl_closed c433trr_closed
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 2) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 21379041387
noncomputable def c434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f20ccc3320c0403203c83cc3f300cc00000c03330001
noncomputable def c434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3ffc3f0cfcff333cc3f330fcf3f
noncomputable def c434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c434tl c434tr
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c434t⟩
theorem c434tl_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tl.values = true := by
  decide +kernel
theorem c434tr_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tr.values = true := by
  decide +kernel
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c434tl c434tr (by decide +kernel) c434tl_closed c434tr_closed
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 21420641467
noncomputable def c435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc3f33ffcfef0f8cfe03cfc3200040323ff000003f03fcfff0c3e
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c435t⟩
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  decide +kernel
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 21391841547
noncomputable def c436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c83010f0403203f03fc00000c00f00001
noncomputable def c436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3ff0fcc03f03383ce03ccc3f
noncomputable def c436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c436tl c436tr
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c436t⟩
theorem c436tl_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tl.values = true := by
  decide +kernel
theorem c436tr_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tr.values = true := by
  decide +kernel
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c436tl c436tr (by decide +kernel) c436tl_closed c436tr_closed
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 21423841547
noncomputable def c437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fe03cc3c100000fc0004032
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c437t⟩
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  decide +kernel
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 22662313207
noncomputable def c438tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f20cc80f23f34ccd0f3403203040010c040c000003000f000cd
noncomputable def c438tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcfc33f3cfccff30fc3f33fcc0f30c3833333cfc3f
noncomputable def c438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c438tl c438tr
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c438t⟩
theorem c438tl_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tl.values = true := by
  decide +kernel
theorem c438tr_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tr.values = true := by
  decide +kernel
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c438tl c438tr (by decide +kernel) c438tl_closed c438tr_closed
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 22694313207
noncomputable def c439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc803ef3340cd333403200340010304f000000c00330030d
noncomputable def c439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0ffcf330fc33f03ccf33fccfc3300ccc330ccccf3
noncomputable def c439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c439tl c439tr
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c439t⟩
theorem c439tl_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tl.values = true := by
  decide +kernel
theorem c439tr_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tr.values = true := by
  decide +kernel
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c439tl c439tr (by decide +kernel) c439tl_closed c439tr_closed
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 1094241247
noncomputable def c440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf300c80ce000400000303c1
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c440t⟩
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  decide +kernel
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 1094241287
noncomputable def c441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc00e033803303043c1000000c0004032
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c441t⟩
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  decide +kernel
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 1094273427
noncomputable def c442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0f300c800e03380c10f0403c0000c00000400d
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c442t⟩
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  decide +kernel
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 1094305427
noncomputable def c443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3003403203380010000c0000f03c1
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c443t⟩
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  decide +kernel
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 1094313427
noncomputable def c444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0f300c800e03380c10f0403c0000c00000400d
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c444t⟩
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  decide +kernel
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 1094385427
noncomputable def c445tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0400fc00004003c0000030003c000303c
noncomputable def c445tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc03ce003cc00f2000f4303d000c800ce
noncomputable def c445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c445tl c445tr
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c445t⟩
theorem c445tl_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tl.values = true := by
  decide +kernel
theorem c445tr_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tr.values = true := by
  decide +kernel
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 2) c445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c445tl c445tr (by decide +kernel) c445tl_closed c445tr_closed
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 1094393427
noncomputable def c446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300f403203380010000c0000f03c1
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c446t⟩
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  decide +kernel
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 1094305447
noncomputable def c447tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300cb03cd000c833c1c0f04c3c100f34300100007000103cf00000000f3003cc3cf003c1
noncomputable def c447tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf3c33ccccf30c3cc00f3c03cc0cf3c3338c0ce0333800cec3cc8cf32c0338ccce
noncomputable def c447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c447tl c447tr
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0xccc00), c447t⟩
theorem c447tl_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tl.values = true := by
  decide +kernel
theorem c447tr_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tr.values = true := by
  decide +kernel
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 2) c447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c447tl c447tr (by decide +kernel) c447tl_closed c447tr_closed
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 1094345447
noncomputable def c448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc130043c1cf04001000003cc0f3001
noncomputable def c448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf333380f3c3cc0cecff4032c0cb0ce
noncomputable def c448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c448tl c448tr
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c448t⟩
theorem c448tl_closed : every (GhostNGram.checkLocal c448M c448S 1) c448tl.values = true := by
  decide +kernel
theorem c448tr_closed : every (GhostNGram.checkLocal c448M c448S 1) c448tr.values = true := by
  decide +kernel
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c448tl c448tr (by decide +kernel) c448tl_closed c448tr_closed
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 1094385447
noncomputable def c449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd30043c130f43fc000003c03f0001
noncomputable def c449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30f380f333cc3f23ff4032c0c80ce
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c449t⟩
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tl.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tr.values = true := by
  decide +kernel
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 2374241467
noncomputable def c450t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30c80ce03cc3c1000003c0004032
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c450t⟩
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  decide +kernel
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 4934241467
noncomputable def c451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e03380f30f04032000003c0004c32
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c451t⟩
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  decide +kernel
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 6214241467
noncomputable def c452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c03300380ce03cc3c100c8001000003c0304c32
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c452t⟩
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  decide +kernel
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 8774241467
noncomputable def c453tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c803320300403c1000c8033c03cf00f00000000300000f00001
noncomputable def c453tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf03f3c00f3033cc00cf0ffc800ce0c3c83cf20cfc80cce
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c453t⟩
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tl.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tr.values = true := by
  decide +kernel
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 2) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 11334241467
noncomputable def c454tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc800320c0c8033203cf0000100000003c00cf003c1
noncomputable def c454tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c0cf30033c03cf003380cce0f3c833f20ffc800f3
noncomputable def c454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c454tl c454tr
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c454t⟩
theorem c454tl_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tl.values = true := by
  decide +kernel
theorem c454tr_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tr.values = true := by
  decide +kernel
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 2) c454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c454tl c454tr (by decide +kernel) c454tl_closed c454tr_closed
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 15174241467
noncomputable def c455t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff03cfc3203380ff00c80010f04c3c000003cf0f0c32
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c455t⟩
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  decide +kernel
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 22854241467
noncomputable def c456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c80ce03cc3c1000003c0004032
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c456t⟩
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  decide +kernel
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 24134241467
noncomputable def c457tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa3e8b8adf128fa00eb7c40124b8adf124fa2e2b7c401240001e9004900eb7c4000000004024fa000079ca3e80001e724fa00eb7c4
noncomputable def c457tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x249f15c68b9f478007a2e249e75c68b9f479d71a2e7d1e0000e08002000048a000004b48040002e2d201249e0000e089278007a2e
noncomputable def c457tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8705) c457tll c457tlr
noncomputable def c457trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x25a4df4780eb8d2249eb8ae349f47ae2b8d2000803ae3280022e2b8ca000800264d80021d71936000915c64d892780eb8d2
noncomputable def c457trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa3e915c56fe8fa1d715bf012515c56fe4fa45715bfa3e8001d6fc0491d715bf000115c5a4c04900075bf93e8001d6fe4fa1d715bf
noncomputable def c457tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 30873235) c457trl c457trr
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2149569731118) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x115c4eb8ae2b01d600240038000), (unpackWindows 7 3 5 0x147d24fa00927d1e493c0020000), c457t⟩
theorem c457tll_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tll.values = true := by
  decide +kernel
theorem c457tlr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tlr.values = true := by
  decide +kernel
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8705) c457tll c457tlr (by decide +kernel) c457tll_closed c457tlr_closed
theorem c457trl_closed : every (GhostNGram.checkLocal c457M c457S 2) c457trl.values = true := by
  decide +kernel
theorem c457trr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457trr.values = true := by
  decide +kernel
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 30873235) c457trl c457trr (by decide +kernel) c457trl_closed c457trr_closed
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 2) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2149569731118) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 1094249487
noncomputable def c458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300c80ce30cc3c1000003c00040cd
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c458t⟩
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  decide +kernel
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 1094257487
noncomputable def c459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0320338c330f0400d000003c00040cd
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c459t⟩
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  decide +kernel
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 1094265487
noncomputable def c460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc00e0338c330f040cd000003c0004032
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c460t⟩
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  decide +kernel
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 1094289487
noncomputable def c461tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf340fcd0300403c100334033c03cf00f00000000300000f00001
noncomputable def c461tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f30ffcc30f3033cc3cf303338303300cc80f320033800f3
noncomputable def c461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c461tl c461tr
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c461t⟩
theorem c461tl_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tl.values = true := by
  decide +kernel
theorem c461tr_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tr.values = true := by
  decide +kernel
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 2) c461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c461tl c461tr (by decide +kernel) c461tl_closed c461tr_closed
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 1094305487
noncomputable def c462tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc800cd00f340fcd03cf0000100000003c00cf003c1
noncomputable def c462tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcc0cf30f3cc33f30c0cc00f303cc800ce0333830f3
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c462t⟩
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tl.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tr.values = true := by
  decide +kernel
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 2) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 1094329487
noncomputable def c463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cc0f3033bcfd00c8c3303f40010f04c3c000003cf0f0cfd
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c463t⟩
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  decide +kernel
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 1094337487
noncomputable def c464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7c3d03f4cfdf0043c1000003c0004c3d
noncomputable def c464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cc0f333cf0323ff7ffd00c80ce
noncomputable def c464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c464tl c464tr
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c464t⟩
theorem c464tl_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tl.values = true := by
  decide +kernel
theorem c464tr_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tr.values = true := by
  decide +kernel
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c464tl c464tr (by decide +kernel) c464tl_closed c464tr_closed
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 1094345487
noncomputable def c465tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fd0f073c13f04001c00403c0003000c0f0c01
noncomputable def c465tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f333cccce30cc0f330380cecff4032c0cb0ce
noncomputable def c465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c465tl c465tr
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c465t⟩
theorem c465tl_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tl.values = true := by
  decide +kernel
theorem c465tr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tr.values = true := by
  decide +kernel
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c465tl c465tr (by decide +kernel) c465tl_closed c465tr_closed
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 1094377487
noncomputable def c466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300c80ce30cc3c1000003c00040fd
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c466t⟩
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  decide +kernel
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 1097449207
noncomputable def c467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf300c80ce0f04000000400d
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c467t⟩
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  decide +kernel
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 1097473207
noncomputable def c468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc00e03380330f0400d00000010304032
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c468t⟩
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  decide +kernel
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 1097529207
noncomputable def c469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03203383c10000c00000403d
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c469t⟩
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  decide +kernel
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 8777545207
noncomputable def c470tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3043c10c073010304001c00730000003003c00c01
noncomputable def c470tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8c320ff73fd00cb33d03f703d3f0403d0cf70fd
noncomputable def c470tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c470tll c470tlr
noncomputable def c470trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33b0ce303830e3c383f23fc80f2ccc8f3233c800e
noncomputable def c470trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfcfcc0cfc33f0f333ccfce0f3b3ce03cc3f3
noncomputable def c470tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c470trl c470trr
noncomputable def c470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c470tl c470tr
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c470t⟩
theorem c470tll_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tll.values = true := by
  decide +kernel
theorem c470tlr_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tlr.values = true := by
  decide +kernel
theorem c470tl_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c470tll c470tlr (by decide +kernel) c470tll_closed c470tlr_closed
theorem c470trl_closed : every (GhostNGram.checkLocal c470M c470S 1) c470trl.values = true := by
  decide +kernel
theorem c470trr_closed : every (GhostNGram.checkLocal c470M c470S 1) c470trr.values = true := by
  decide +kernel
theorem c470tr_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c470trl c470trr (by decide +kernel) c470trl_closed c470trr_closed
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c470tl c470tr (by decide +kernel) c470tl_closed c470tr_closed
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 21577545207
noncomputable def c471tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf04301cc04f013f0000100003c0cf03001
noncomputable def c471tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c83fdcff4032ccf40fd00f703d0cf70fd
noncomputable def c471tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c471tll c471tlr
noncomputable def c471trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf380cec338ccecfc8ff2c3c8cf20fc8c0e
noncomputable def c471trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff0fcf3f33f380f3c3ccff3
noncomputable def c471tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c471trl c471trr
noncomputable def c471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c471tl c471tr
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c471t⟩
theorem c471tll_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tll.values = true := by
  decide +kernel
theorem c471tlr_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tlr.values = true := by
  decide +kernel
theorem c471tl_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c471tll c471tlr (by decide +kernel) c471tll_closed c471tlr_closed
theorem c471trl_closed : every (GhostNGram.checkLocal c471M c471S 1) c471trl.values = true := by
  decide +kernel
theorem c471trr_closed : every (GhostNGram.checkLocal c471M c471S 1) c471trr.values = true := by
  decide +kernel
theorem c471tr_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c471trl c471trr (by decide +kernel) c471trl_closed c471trr_closed
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c471tl c471tr (by decide +kernel) c471tl_closed c471tr_closed
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 15177553207
noncomputable def c472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4c3df0f43c10003c00000403d
noncomputable def c472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc0f330fcc33f3f4032033bc33
noncomputable def c472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c472tl c472tr
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c472t⟩
theorem c472tl_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tl.values = true := by
  decide +kernel
theorem c472tr_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tr.values = true := by
  decide +kernel
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c472tl c472tr (by decide +kernel) c472tl_closed c472tr_closed
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 2383841207
noncomputable def c473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf03380f30f040000004032
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c473t⟩
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  decide +kernel
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 3663841207
noncomputable def c474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf03380f30f040000004032
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c474t⟩
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  decide +kernel
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 15183849207
noncomputable def c475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00c80ce03cc3c10000c00000400d
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c475t⟩
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  decide +kernel
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 15183857207
noncomputable def c476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00c80ce03cc3c10000c00000400d
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c476t⟩
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  decide +kernel
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 15183865207
noncomputable def c477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00c80ce03cc3c10000c00000400d
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c477t⟩
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  decide +kernel
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 15183873207
noncomputable def c478t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc03f00380ce00cc3c100340010000c000304032
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c478t⟩
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  decide +kernel
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 15183889207
noncomputable def c479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00c80ce03cc3c10000c00000400d
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c479t⟩
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  decide +kernel
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 15183897207
noncomputable def c480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00c80ce03cc3c10000c00000400d
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c480t⟩
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  decide +kernel
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 15183905207
noncomputable def c481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00c80ce03cc3c10000c00000400d
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c481t⟩
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  decide +kernel
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 15183913207
noncomputable def c482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc03f00380ce00cc3c100340010000c000304032
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c482t⟩
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  decide +kernel
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 15183929207
noncomputable def c483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00c80ce03cc3c10000c00000403d
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c483t⟩
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  decide +kernel
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 15183937207
noncomputable def c484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f403df0f4cfd3007c010000c0000043c1
noncomputable def c484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03cccf3f3cf0323ff7ffd00c80ce
noncomputable def c484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c484tl c484tr
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c484t⟩
theorem c484tl_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tl.values = true := by
  decide +kernel
theorem c484tr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tr.values = true := by
  decide +kernel
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c484tl c484tr (by decide +kernel) c484tl_closed c484tr_closed
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 15183953207
noncomputable def c485tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd00f4c3df0f40010000c00f0003c1
noncomputable def c485tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f03cc03f30fcc33f3f4032033bc33
noncomputable def c485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c485tl c485tr
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c485t⟩
theorem c485tl_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tl.values = true := by
  decide +kernel
theorem c485tr_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tr.values = true := by
  decide +kernel
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c485tl c485tr (by decide +kernel) c485tl_closed c485tr_closed
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 15183977207
noncomputable def c486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc03f00380ce00cc3c100f40010000c000304032
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c486t⟩
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  decide +kernel
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 15183993207
noncomputable def c487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00c80ce03cc3c10000c00000403d
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c487t⟩
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  decide +kernel
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 16463889207
noncomputable def c488tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c01c0004300103004cf00000000f00c3c000001
noncomputable def c488tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03200f3703cd000c8c3c10f00403c1c0f0433c1
noncomputable def c488tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52225) c488tll c488tlr
noncomputable def c488trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf30333b0cce3333b00cec3cc8cf3200338c0ce
noncomputable def c488trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f3f000ff003f03cfcccf30c3cc0cf3c33cc3cf3
noncomputable def c488tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196851) c488trl c488trr
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0xccc00), c488t⟩
theorem c488tll_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tll.values = true := by
  decide +kernel
theorem c488tlr_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tlr.values = true := by
  decide +kernel
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52225) c488tll c488tlr (by decide +kernel) c488tll_closed c488tlr_closed
theorem c488trl_closed : every (GhostNGram.checkLocal c488M c488S 2) c488trl.values = true := by
  decide +kernel
theorem c488trr_closed : every (GhostNGram.checkLocal c488M c488S 2) c488trr.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196851) c488trl c488trr (by decide +kernel) c488trl_closed c488trr_closed
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 2) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 19023889207
noncomputable def c489tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc80f3200f340fcd000c80c0100f040f000000003000000400cd
noncomputable def c489tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f03cfc33f30ffcc003f0c3cc0cf3033383033003cc3cf3
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c489t⟩
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tl.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tr.values = true := by
  decide +kernel
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 2) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 1126305227
noncomputable def c490tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c100f3400010c0043f0133f00300c00000c00030f003f0c
noncomputable def c490tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf30ffcc0cfe003cc30f330fc8cff2000c8c03203cc800fe
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c490t⟩
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tl.values = true := by
  decide +kernel
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tr.values = true := by
  decide +kernel
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 2) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 1126313227
noncomputable def c491tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc03c000c0c30030000030003003300
noncomputable def c491tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3030ccc3300ccf00fc00030c0c
noncomputable def c491tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 960) c491tlll c491tllr
noncomputable def c491tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3004001c0073ccc330ccc0f30fcc
noncomputable def c491tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf070c1cc04f010304cc1
noncomputable def c491tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c491tlrl c491tlrr
noncomputable def c491tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c491tll c491tlr
noncomputable def c491trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc83cdcf340cdc03430dcc370cd
noncomputable def c491trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fb3f200fb0f20ccb33203c83f2
noncomputable def c491trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c491trll c491trlr
noncomputable def c491trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc033c0cc3feccf80fec3fb3fe
noncomputable def c491trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcf0f3ccccf3303cccf3
noncomputable def c491trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c491trrl c491trrr
noncomputable def c491tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c491trl c491trr
noncomputable def c491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c491tl c491tr
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c491t⟩
theorem c491tlll_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tlll.values = true := by
  decide +kernel
theorem c491tllr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tllr.values = true := by
  decide +kernel
theorem c491tll_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 960) c491tlll c491tllr (by decide +kernel) c491tlll_closed c491tllr_closed
theorem c491tlrl_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tlrl.values = true := by
  decide +kernel
theorem c491tlrr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tlrr.values = true := by
  decide +kernel
theorem c491tlr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c491tlrl c491tlrr (by decide +kernel) c491tlrl_closed c491tlrr_closed
theorem c491tl_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c491tll c491tlr (by decide +kernel) c491tll_closed c491tlr_closed
theorem c491trll_closed : every (GhostNGram.checkLocal c491M c491S 1) c491trll.values = true := by
  decide +kernel
theorem c491trlr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491trlr.values = true := by
  decide +kernel
theorem c491trl_closed : every (GhostNGram.checkLocal c491M c491S 1) c491trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c491trll c491trlr (by decide +kernel) c491trll_closed c491trlr_closed
theorem c491trrl_closed : every (GhostNGram.checkLocal c491M c491S 1) c491trrl.values = true := by
  decide +kernel
theorem c491trrr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491trrr.values = true := by
  decide +kernel
theorem c491trr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c491trrl c491trrr (by decide +kernel) c491trrl_closed c491trrr_closed
theorem c491tr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c491trl c491trr (by decide +kernel) c491trl_closed c491trr_closed
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c491tl c491tr (by decide +kernel) c491tl_closed c491tr_closed
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 1126345227
noncomputable def c492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd3007c010f07c0c00030003030001
noncomputable def c492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f3f80f333cc0fefff4032c0c8cfe
noncomputable def c492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c492tl c492tr
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c492t⟩
theorem c492tl_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tl.values = true := by
  decide +kernel
theorem c492tr_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tr.values = true := by
  decide +kernel
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c492tl c492tr (by decide +kernel) c492tl_closed c492tr_closed
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 1126385227
noncomputable def c493tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x56d5b02637a3c26e9200009c44a495b00000a240009b02637a3c26d5b02637a3c92b7400000100dd25800000a240000000000100a4b140000010001374000001000009b00000a24
noncomputable def c493tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x26d5b8dded55156d5b8dded5510009b00002551a495b000025510009b8dded551000008dde72010000000131201013740013195cdab740013195c0000000002201dd25800002551
noncomputable def c493tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1528948227873860) c493tll c493tlr
noncomputable def c493trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x26e92026377aa56e92026377aa92b6a0000048a0000002637792000044c6efd9e000040000048aa4b0a0000048a56e92001315610000400131beddd24a00131bed0136a0000048a
noncomputable def c493trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xdab744c6ef6cb0009b000098aba495b000098ab013744c6ef6cb000004c6ef3830000000009893dab6a4c6efdb60000400009dc6dd24a00009dc6dd258000098ab
noncomputable def c493tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 21347269803446) c493trl c493trr
noncomputable def c493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 684523298952545) c493tl c493tr
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 4 5 0x2637001314c6ef0000900000), (unpackWindows 14 4 5 0x56d5b26d5ba495b0009bdd258dab740137456e9226e92dab6a0136add24a0000400000), c493t⟩
theorem c493tll_closed : every (GhostNGram.checkLocal c493M c493S 3) c493tll.values = true := by
  decide +kernel
theorem c493tlr_closed : every (GhostNGram.checkLocal c493M c493S 3) c493tlr.values = true := by
  decide +kernel
theorem c493tl_closed : every (GhostNGram.checkLocal c493M c493S 3) c493tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1528948227873860) c493tll c493tlr (by decide +kernel) c493tll_closed c493tlr_closed
theorem c493trl_closed : every (GhostNGram.checkLocal c493M c493S 3) c493trl.values = true := by
  decide +kernel
theorem c493trr_closed : every (GhostNGram.checkLocal c493M c493S 3) c493trr.values = true := by
  decide +kernel
theorem c493tr_closed : every (GhostNGram.checkLocal c493M c493S 3) c493tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 21347269803446) c493trl c493trr (by decide +kernel) c493trl_closed c493trr_closed
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 3) c493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 684523298952545) c493tl c493tr (by decide +kernel) c493tl_closed c493tr_closed
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 1126393227
noncomputable def c494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c1c004c013f303cccf30001c330c0c033000c0003000c030ccc
noncomputable def c494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f3c3cf3fe03cccf3c3fb03203fb3fd3f043fd00c83fe
noncomputable def c494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c494tl c494tr
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c494t⟩
theorem c494tl_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tl.values = true := by
  decide +kernel
theorem c494tr_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tr.values = true := by
  decide +kernel
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c494tl c494tr (by decide +kernel) c494tl_closed c494tr_closed
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 1126241247
noncomputable def c495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f300c80fec3f83c1cf040010000c0cc004fc1
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c495t⟩
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  decide +kernel
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 1126305267
noncomputable def c496tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03200f340fcd000c8000100000300c0fc3003c1
noncomputable def c496tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc30f3033cc0cfe30fc8cff2003f800f3
noncomputable def c496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c496tl c496tr
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c496t⟩
theorem c496tl_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tl.values = true := by
  decide +kernel
theorem c496tr_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tr.values = true := by
  decide +kernel
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 2) c496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c496tl c496tr (by decide +kernel) c496tl_closed c496tr_closed
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 1126313267
noncomputable def c497tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0040c13330fcc0004fc03030f000000c003300f0c
noncomputable def c497tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd0f3430dcc340cd3f0400d33043c1cf0700d
noncomputable def c497tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c497tll c497tlr
noncomputable def c497trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fb0fec0f833eccfb0f2cfc833200cb032ccc803e
noncomputable def c497trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fccf3303cf0f330cc333cff8033c0cf333
noncomputable def c497tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c497trl c497trr
noncomputable def c497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c497tl c497tr
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c497t⟩
theorem c497tll_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tll.values = true := by
  decide +kernel
theorem c497tlr_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tlr.values = true := by
  decide +kernel
theorem c497tl_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c497tll c497tlr (by decide +kernel) c497tll_closed c497tlr_closed
theorem c497trl_closed : every (GhostNGram.checkLocal c497M c497S 1) c497trl.values = true := by
  decide +kernel
theorem c497trr_closed : every (GhostNGram.checkLocal c497M c497S 1) c497trr.values = true := by
  decide +kernel
theorem c497tr_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c497trl c497trr (by decide +kernel) c497trl_closed c497trr_closed
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c497tl c497tr (by decide +kernel) c497tl_closed c497tr_closed
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 1126345267
noncomputable def c498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cc0f333cccfec0c80fef3fbffd0ff4ffd00040003033c0c0f04032
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c498t⟩
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  decide +kernel
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 1126393267
noncomputable def c499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303d0ff4fc10f073c100f4fcc0004c0c0000c003333001
noncomputable def c499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f33fcccf303cf0f30fcf0fe0ffb03e00cb03203fb3fe
noncomputable def c499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c499tl c499tr
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c499t⟩
theorem c499tl_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tl.values = true := by
  decide +kernel
theorem c499tr_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tr.values = true := by
  decide +kernel
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c499tl c499tr (by decide +kernel) c499tl_closed c499tr_closed
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 1126249287
noncomputable def c500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc133043c1cf040010000c003033001
noncomputable def c500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cc0fec034032c0fb0fe
noncomputable def c500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c500tl c500tr
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c500t⟩
theorem c500tl_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tl.values = true := by
  decide +kernel
theorem c500tr_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tr.values = true := by
  decide +kernel
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c500tl c500tr (by decide +kernel) c500tl_closed c500tr_closed
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 1126257287
noncomputable def c501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc133043c1cf040010000c003033001
noncomputable def c501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cc0fec034032c0fb0fe
noncomputable def c501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c501tl c501tr
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c501t⟩
theorem c501tl_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tl.values = true := by
  decide +kernel
theorem c501tr_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tr.values = true := by
  decide +kernel
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c501tl c501tr (by decide +kernel) c501tl_closed c501tr_closed
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 1126265287
noncomputable def c502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc133043c1cf040010000c003033001
noncomputable def c502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cc0fec034032c0fb0fe
noncomputable def c502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c502tl c502tr
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c502t⟩
theorem c502tl_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tl.values = true := by
  decide +kernel
theorem c502tr_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tr.values = true := by
  decide +kernel
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c502tl c502tr (by decide +kernel) c502tl_closed c502tr_closed
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 1126273287
noncomputable def c503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c13f070c133043c100070010000c0030300c1
noncomputable def c503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f3c0f80fec03403200fb0fe
noncomputable def c503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c503tl c503tr
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c503t⟩
theorem c503tl_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tl.values = true := by
  decide +kernel
theorem c503tr_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tr.values = true := by
  decide +kernel
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c503tl c503tr (by decide +kernel) c503tl_closed c503tr_closed
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 1126289287
noncomputable def c504t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300cc00f3300f8c00d000c800fe00f0400010c30730000000030000c030000d
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c504t⟩
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 2) c504t.values = true := by
  decide +kernel
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 1126313287
noncomputable def c505tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13c30001c004cc00000c003c00c0c
noncomputable def c505tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3700d0c34fc133043c1cf0400d
noncomputable def c505tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c505tll c505tlr
noncomputable def c505trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f833eccf803ec3340320ccb03e
noncomputable def c505trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ccf3303cc33300cf03330cf333
noncomputable def c505tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c505trl c505trr
noncomputable def c505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c505tl c505tr
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c505t⟩
theorem c505tll_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tll.values = true := by
  decide +kernel
theorem c505tlr_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tlr.values = true := by
  decide +kernel
theorem c505tl_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c505tll c505tlr (by decide +kernel) c505tll_closed c505tlr_closed
theorem c505trl_closed : every (GhostNGram.checkLocal c505M c505S 1) c505trl.values = true := by
  decide +kernel
theorem c505trr_closed : every (GhostNGram.checkLocal c505M c505S 1) c505trr.values = true := by
  decide +kernel
theorem c505tr_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c505trl c505trr (by decide +kernel) c505trl_closed c505trr_closed
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c505tl c505tr (by decide +kernel) c505tl_closed c505tr_closed
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 1126329287
noncomputable def c506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc133043c1cf040010000c003033001
noncomputable def c506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cc0fec0f4032c0fb0fe
noncomputable def c506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c506tl c506tr
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c506t⟩
theorem c506tl_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tl.values = true := by
  decide +kernel
theorem c506tr_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tr.values = true := by
  decide +kernel
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c506tl c506tr (by decide +kernel) c506tl_closed c506tr_closed
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 1126337287
noncomputable def c507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f403dc0f4fc10f073c1ff04cc13007c0100040003000c0cc007cc1
noncomputable def c507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3c3cccf3c0cc0fec3f80f3c0cbffd00cb3fdf3f43fd3ff703e
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c507t⟩
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tl.values = true := by
  decide +kernel
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tr.values = true := by
  decide +kernel
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 1126377287
noncomputable def c508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf070c133043c100070010000c0030300c1
noncomputable def c508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cf0fec0cc0f300fb03e00f703d00c80fe
noncomputable def c508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c508tl c508tr
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c508t⟩
theorem c508tl_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tl.values = true := by
  decide +kernel
theorem c508tr_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tr.values = true := by
  decide +kernel
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c508tl c508tr (by decide +kernel) c508tl_closed c508tr_closed
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 1126241327
noncomputable def c509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03203f8001000000c30303c1
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c509t⟩
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  decide +kernel
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 2406241387
noncomputable def c510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0fe03cc3c10000c0c0004032
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c510t⟩
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  decide +kernel
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 3686241387
noncomputable def c511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0fe03cc3c10000c0c0004032
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c511t⟩
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  decide +kernel
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 4966241387
noncomputable def c512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0fe03cc3c10000c0c0004032
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c512t⟩
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  decide +kernel
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 8806241387
noncomputable def c513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0fe03cc3c10000c0c0004032
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c513t⟩
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  decide +kernel
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 10086241387
noncomputable def c514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0fe03cc3c10000c0c0004032
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c514t⟩
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  decide +kernel
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 11366241387
noncomputable def c515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0fe03cc3c10000c0c0004032
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c515t⟩
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  decide +kernel
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 21606241387
noncomputable def c516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c13f300010c04f0c00000c03030ccc
noncomputable def c516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f03cc3f300fc0fe0cc80f20fc83fe
noncomputable def c516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c516tl c516tr
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c516t⟩
theorem c516tl_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tl.values = true := by
  decide +kernel
theorem c516tr_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tr.values = true := by
  decide +kernel
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c516tl c516tr (by decide +kernel) c516tl_closed c516tr_closed
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 24166241387
noncomputable def c517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc3f300fc3fe03c80fe03cc03200043c133300003030f0c3f30332
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c517t⟩
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  decide +kernel
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 25446241387
noncomputable def c518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0fe03cc3c10000c0c0004032
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c518t⟩
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  decide +kernel
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 1126305427
noncomputable def c519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f80f3303403200f80010f07c000000c0030f000d
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c519t⟩
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  decide +kernel
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 1126385427
noncomputable def c520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf330f403203f80010003c0030f03c1
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c520t⟩
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  decide +kernel
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 1126305447
noncomputable def c521tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x276eb8ca9840021e32c6d013b15c59740000171201013a03c59749db9e32a610000000880404ec658bbc276e000080404d80f19300000000040004e8000bac013715c64c000061e9201
noncomputable def c521tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x276e78ae34c9dbae2b8d3276e001e24c0022e2cdf600012c3d20c000000b893ede915c5728002000bec6ede803c57280004658792edc80000e08002000058a00092c3fa980021e2cdf6
noncomputable def c521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 585313389) c521tl c521tr
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x119617191e328ae203c6587ae2b3c56002c0038000), (unpackWindows 4 3 5 0x13a4edc0020000), c521t⟩
theorem c521tl_closed : every (GhostNGram.checkLocal c521M c521S 2) c521tl.values = true := by
  decide +kernel
theorem c521tr_closed : every (GhostNGram.checkLocal c521M c521S 2) c521tr.values = true := by
  decide +kernel
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 2) c521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 585313389) c521tl c521tr (by decide +kernel) c521tl_closed c521tr_closed
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 1126345447
noncomputable def c522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43c10ff40010000c3cf0f3c01
noncomputable def c522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc0f333cccfe00cb03203fbcfe
noncomputable def c522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c522tl c522tr
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c522t⟩
theorem c522tl_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tl.values = true := by
  decide +kernel
theorem c522tr_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tr.values = true := by
  decide +kernel
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c522tl c522tr (by decide +kernel) c522tl_closed c522tr_closed
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 1126385447
noncomputable def c523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff4ffdf0f7c010f07cfdfff3cfc3ff3c3c0000c3c33f0001
noncomputable def c523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf30fcc0f33ffbffe33cccfef3f83f200cb03203f83fe
noncomputable def c523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c523tl c523tr
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c523t⟩
theorem c523tl_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tl.values = true := by
  decide +kernel
theorem c523tr_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tr.values = true := by
  decide +kernel
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c523tl c523tr (by decide +kernel) c523tl_closed c523tr_closed
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 2406241467
noncomputable def c524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c0043c1cf04c3c000003cc0f0001
noncomputable def c524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccfc3cc0cfc33f0fe30cbc3203f80f3
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c524t⟩
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tl.values = true := by
  decide +kernel
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tr.values = true := by
  decide +kernel
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 8806241467
noncomputable def c525tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf320c3c800320300403c13c0c80f3c0fcf0303c000000f0000cf00001
noncomputable def c525tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3c3fcf033cc30cf00f3c00fe033f83ff20cfc8f3f23ffc800f3
noncomputable def c525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c525tl c525tr
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c525t⟩
theorem c525tl_closed : every (GhostNGram.checkLocal c525M c525S 2) c525tl.values = true := by
  decide +kernel
theorem c525tr_closed : every (GhostNGram.checkLocal c525M c525S 2) c525tr.values = true := by
  decide +kernel
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 2) c525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c525tl c525tr (by decide +kernel) c525tl_closed c525tr_closed
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 15206241467
noncomputable def c526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc3203f80f300043c10000c3cf0f0032
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c526t⟩
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  decide +kernel
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 21606241467
noncomputable def c527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0f333fccfef0c80fef3f83c1fff00010ff000030f3c3c3ff0032
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c527t⟩
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  decide +kernel
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 25446241467
noncomputable def c528tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbd6eb8aeb12f5b80ebac40126b8aeb1275bae2bac401260001e9004980ebac40000000040275b800079cbd6e0001e7275b80ebac4
noncomputable def c528tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x24eb15c6ebab7a8007bae24ea75c6ebab7a9d71baeadde0000e08002000048a000004b48040002e2d20124de0000e0893a8007bae
noncomputable def c528tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8705) c528tll c528tlr
noncomputable def c528trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x803ae33c04980075bf9d6e001d6fef5b80075bf00000025a4c0001d71693000800266d80021d719b6000915c66d80004571693
noncomputable def c528trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xadeab8ae37c93a80eb8dfadea03ae37c93aae2b8df012715c575e75bc5715d7012675c575e75b9d715d7bd6e75c575ef5bc5715d7
noncomputable def c528tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 585283791) c528trl c528trr
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2987893660590) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x115c4eb8ae2b01d600240038000), (unpackWindows 7 3 5 0x17ade75bd6f524ea024c0020000), c528t⟩
theorem c528tll_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tll.values = true := by
  decide +kernel
theorem c528tlr_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tlr.values = true := by
  decide +kernel
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8705) c528tll c528tlr (by decide +kernel) c528tll_closed c528tlr_closed
theorem c528trl_closed : every (GhostNGram.checkLocal c528M c528S 2) c528trl.values = true := by
  decide +kernel
theorem c528trr_closed : every (GhostNGram.checkLocal c528M c528S 2) c528trr.values = true := by
  decide +kernel
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 585283791) c528trl c528trr (by decide +kernel) c528trl_closed c528trr_closed
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 2) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2987893660590) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 1126249487
noncomputable def c529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c0043c1cf04c3c000003cc0f0001
noncomputable def c529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f330cfc3303cc0fec334ccd00cb0fe
noncomputable def c529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c529tl c529tr
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c529t⟩
theorem c529tl_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tl.values = true := by
  decide +kernel
theorem c529tr_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tr.values = true := by
  decide +kernel
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c529tl c529tr (by decide +kernel) c529tl_closed c529tr_closed
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 1126257487
noncomputable def c530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3f0cc0f303f8ccd00cb0fe3f043c1cf040010000c3cc00700d
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c530t⟩
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  decide +kernel
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 1126265487
noncomputable def c531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd0f073c13f040010000c0030f3001
noncomputable def c531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cfc3303cc0fe3334032c0fb0fe
noncomputable def c531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c531tl c531tr
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c531t⟩
theorem c531tl_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tl.values = true := by
  decide +kernel
theorem c531tr_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tr.values = true := by
  decide +kernel
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c531tl c531tr (by decide +kernel) c531tl_closed c531tr_closed
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 1126289487
noncomputable def c532tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcd0ff3430cd0300403c100f340f3c0fcf0303c000000f0000cf00001
noncomputable def c532tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffccfff30f3cc33f33cfcc00f30c3cc0cfe03cc800fe3c0cc0cf3
noncomputable def c532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c532tl c532tr
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c532t⟩
theorem c532tl_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tl.values = true := by
  decide +kernel
theorem c532tr_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tr.values = true := by
  decide +kernel
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 2) c532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c532tl c532tr (by decide +kernel) c532tl_closed c532tr_closed
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 1126297487
noncomputable def c533tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf343fcd00c340f0d0c334000103004333c00000303c0fcf003c1
noncomputable def c533tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f33ffccf0f3033ccfcf3033f8f03300cc80f32003f800f3
noncomputable def c533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c533tl c533tr
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c533t⟩
theorem c533tl_closed : every (GhostNGram.checkLocal c533M c533S 2) c533tl.values = true := by
  decide +kernel
theorem c533tr_closed : every (GhostNGram.checkLocal c533M c533S 2) c533tr.values = true := by
  decide +kernel
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 2) c533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c533tl c533tr (by decide +kernel) c533tl_closed c533tr_closed
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 1126305487
noncomputable def c534tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf3430cd0f334030d0000403c103c34333c0c0f03c3c0cf0000000c3003cc00ff003f3c
noncomputable def c534tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff33f3ccf3f3003ccf3333fcccf0f33c0cc00fe033f8033e000c80c3203cf8fc33
noncomputable def c534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c534tl c534tr
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c534t⟩
theorem c534tl_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tl.values = true := by
  decide +kernel
theorem c534tr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tr.values = true := by
  decide +kernel
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 2) c534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c534tl c534tr (by decide +kernel) c534tl_closed c534tr_closed
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 1126329487
noncomputable def c535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3303cfcfd00c80fe00043c10000c3cf0f0cfd
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c535t⟩
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  decide +kernel
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 1126337487
noncomputable def c536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf0f4cfdf3f7c010000c3c00043c1
noncomputable def c536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc0f333cc0fefff4032c0cbc33
noncomputable def c536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c536tl c536tr
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c536t⟩
theorem c536tl_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tl.values = true := by
  decide +kernel
theorem c536tr_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tr.values = true := by
  decide +kernel
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c536tl c536tr (by decide +kernel) c536tl_closed c536tr_closed
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 1126241527
noncomputable def c537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x43fc3ff00fc00003c030f0cfc
noncomputable def c537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe03cc3f20f0403203c80fe
noncomputable def c537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c537tl c537tr
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c537t⟩
theorem c537tl_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tl.values = true := by
  decide +kernel
theorem c537tr_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tr.values = true := by
  decide +kernel
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c537tl c537tr (by decide +kernel) c537tl_closed c537tr_closed
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 1126241567
noncomputable def c538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf300c80fe000400030f03c1
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c538t⟩
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  decide +kernel
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 2406241587
noncomputable def c539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00c80fe03cc001000003c30f03c1
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c539t⟩
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  decide +kernel
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 8806241587
noncomputable def c540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3033c0320cc80fe3cf0001000030030f03c1
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c540t⟩
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  decide +kernel
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 10086241587
noncomputable def c541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c3f3033c3fe0fc80fe03cc0320c043c13ff000030f0cfc00040f2
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c541t⟩
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  decide +kernel
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 11366241587
noncomputable def c542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c33203f80f300043c10000c3c3cf0032
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c542t⟩
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  decide +kernel
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 15206241587
noncomputable def c543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0fe03cc3c10000c3c0004032
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c543t⟩
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  decide +kernel
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 21606241587
noncomputable def c544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040010c04cfc00003c030f0ffc
noncomputable def c544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fc3fe03c83f203f80f3
noncomputable def c544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c544tl c544tr
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c544t⟩
theorem c544tl_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tl.values = true := by
  decide +kernel
theorem c544tr_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tr.values = true := by
  decide +kernel
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c544tl c544tr (by decide +kernel) c544tl_closed c544tr_closed
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 22886241587
noncomputable def c545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0fe03cc3c10000c3c0004032
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c545t⟩
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  decide +kernel
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 24166241587
noncomputable def c546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff03cc0fe0ff83f300c80010f04cfc0000c3c3ff03f2
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c546t⟩
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  decide +kernel
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 25446241587
noncomputable def c547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc0f303f83fe0fcc0010f04cfc0000c3c3ff0032
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c547t⟩
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  decide +kernel
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 1129449367
noncomputable def c548tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3330cfc000330ccc000000c00030300c3c0
noncomputable def c548tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3403c10c034330103f3000010c0043f01
noncomputable def c548tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 972) c548tll c548tlr
noncomputable def c548trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c80f32303c8c03200f340fcd000c80332
noncomputable def c548trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc0cf30cfcc00f333fc800fe033f830f3
noncomputable def c548tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c548trl c548trr
noncomputable def c548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c548tl c548tr
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c548t⟩
theorem c548tll_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tll.values = true := by
  decide +kernel
theorem c548tlr_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tlr.values = true := by
  decide +kernel
theorem c548tl_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 972) c548tll c548tlr (by decide +kernel) c548tll_closed c548tlr_closed
theorem c548trl_closed : every (GhostNGram.checkLocal c548M c548S 2) c548trl.values = true := by
  decide +kernel
theorem c548trr_closed : every (GhostNGram.checkLocal c548M c548S 2) c548trr.values = true := by
  decide +kernel
theorem c548tr_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c548trl c548trr (by decide +kernel) c548trl_closed c548trr_closed
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 2) c548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c548tl c548tr (by decide +kernel) c548tl_closed c548tr_closed
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 1129449467
noncomputable def c549tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc130373c1f0043c13f04001c0040fc0003000c3f0c01
noncomputable def c549tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3c3f80f3c3cf03230fbfcdcf34fcd00c80fe
noncomputable def c549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c549tl c549tr
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c549t⟩
theorem c549tl_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tl.values = true := by
  decide +kernel
theorem c549tr_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tr.values = true := by
  decide +kernel
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c549tl c549tr (by decide +kernel) c549tl_closed c549tr_closed
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 1129489367
noncomputable def c550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03203f83c1000000c0004c0d
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c550t⟩
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  decide +kernel
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 1129489387
noncomputable def c551tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x7001c03030ccc333003c00c0000030000c0000c
noncomputable def c551tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c340cd003700d30343c1cf070c13c040c13304fc1
noncomputable def c551tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c551tll c551tlr
noncomputable def c551trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfb03ecccb0f2cfc8032c0cb3cd33343cd3f34332
noncomputable def c551trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff330cc0f3c3cf3fe00cf0feccf80fe0ffb033
noncomputable def c551tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c551trl c551trr
noncomputable def c551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c551tl c551tr
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c551t⟩
theorem c551tll_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tll.values = true := by
  decide +kernel
theorem c551tlr_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tlr.values = true := by
  decide +kernel
theorem c551tl_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c551tll c551tlr (by decide +kernel) c551tll_closed c551tlr_closed
theorem c551trl_closed : every (GhostNGram.checkLocal c551M c551S 1) c551trl.values = true := by
  decide +kernel
theorem c551trr_closed : every (GhostNGram.checkLocal c551M c551S 1) c551trr.values = true := by
  decide +kernel
theorem c551tr_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c551trl c551trr (by decide +kernel) c551trl_closed c551trr_closed
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c551tl c551tr (by decide +kernel) c551tl_closed c551tr_closed
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 1129489567
noncomputable def c552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc3fe03cc0f200c833203f8ccd3034f0d000400000f033c0f04fcd
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c552t⟩
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  decide +kernel
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 1129489587
noncomputable def c553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03203f83c1000003c0004c0d
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c553t⟩
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  decide +kernel
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 1129505207
noncomputable def c554tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x32300c83f0d00f340fcd0fc0403c10000000010c004300d
noncomputable def c554tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcc00f30c3cc0cf3030f800fe30fc8cff2000f80cfe
noncomputable def c554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c554tl c554tr
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c554t⟩
theorem c554tl_closed : every (GhostNGram.checkLocal c554M c554S 2) c554tl.values = true := by
  decide +kernel
theorem c554tr_closed : every (GhostNGram.checkLocal c554M c554S 2) c554tr.values = true := by
  decide +kernel
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 2) c554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c554tl c554tr (by decide +kernel) c554tl_closed c554tr_closed
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 8809513207
noncomputable def c555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0fe03ccc0d00000010f04032
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c555t⟩
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 1) c555t.values = true := by
  decide +kernel
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 21609513207
noncomputable def c556tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd3034f0d333430100000c000043c1
noncomputable def c556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f03cc3f300fc0fe0cc80f20fc83fe
noncomputable def c556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c556tl c556tr
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c556t⟩
theorem c556tl_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tl.values = true := by
  decide +kernel
theorem c556tr_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tr.values = true := by
  decide +kernel
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c556tl c556tr (by decide +kernel) c556tl_closed c556tr_closed
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 1129529207
noncomputable def c557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03203f83c10003c000004c3d
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c557t⟩
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  decide +kernel
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 15209553207
noncomputable def c558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3f0fc0fef3f4032f0ccc3df0f40010003c000f04cfd
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c558t⟩
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  decide +kernel
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 1129569367
noncomputable def c559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0320cc80fe0f04c3d00000cc0004f3d
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c559t⟩
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  decide +kernel
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 1129569387
noncomputable def c560tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc004c01cf330cc0f300013f003c0cf030c000000c033000cc
noncomputable def c560tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f70fdccf4c3d0cf4f3dcf04cc10f040c1cc04f01c304fc1
noncomputable def c560tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c560tll c560tlr
noncomputable def c560trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f833ecfcb0f20fc803ecccb0320cc8ffd0ff73fd00c80f2
noncomputable def c560trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f33fcccf303cf0f30fcc333cccc3fe03fb0fecff8f33
noncomputable def c560tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c560trl c560trr
noncomputable def c560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c560tl c560tr
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c560t⟩
theorem c560tll_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tll.values = true := by
  decide +kernel
theorem c560tlr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tlr.values = true := by
  decide +kernel
theorem c560tl_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c560tll c560tlr (by decide +kernel) c560tll_closed c560tlr_closed
theorem c560trl_closed : every (GhostNGram.checkLocal c560M c560S 1) c560trl.values = true := by
  decide +kernel
theorem c560trr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560trr.values = true := by
  decide +kernel
theorem c560tr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c560trl c560trr (by decide +kernel) c560trl_closed c560trr_closed
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c560tl c560tr (by decide +kernel) c560tl_closed c560tr_closed
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 1129569567
noncomputable def c561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f303f80320fc83fe33f43c130f43fc00000fc0004ffd
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c561t⟩
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  decide +kernel
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 1129569587
noncomputable def c562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcc0fe3ff40320ff83c130f43fc00000fc0004cfd
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c562t⟩
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  decide +kernel
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 1129585207
noncomputable def c563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf300c80fe0f040000004c3d
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c563t⟩
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  decide +kernel
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 8809593207
noncomputable def c564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3033c0320cc80fe0f04c3d00003000004f3d
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c564t⟩
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  decide +kernel
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 21609593207
noncomputable def c565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4c3d33f430100003c000043c1
noncomputable def c565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fc3fe03c83f203f80f3
noncomputable def c565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c565tl c565tr
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c565t⟩
theorem c565tl_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tl.values = true := by
  decide +kernel
theorem c565tr_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tr.values = true := by
  decide +kernel
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 1) c565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c565tl c565tr (by decide +kernel) c565tl_closed c565tr_closed
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 2412641227
noncomputable def c566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf03cf0f303fbc3230fb0fe3f043c1cf04001000300cc004032
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c566t⟩
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  decide +kernel
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 2412641247
noncomputable def c567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf03cf0f303fbc3230fb0fe3f043c1cf04001000300cc004032
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c567t⟩
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  decide +kernel
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 2412641267
noncomputable def c568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf03cf0f303fbc3230fb0fe3f043c1cf04001000300cc004032
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c568t⟩
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  decide +kernel
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 2412641287
noncomputable def c569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc100cb0c10f073c10007001000000cc0300c1
noncomputable def c569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cf333c0f3c3cc0cf03fb0fef0c803e30f8033
noncomputable def c569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c569tl c569tr
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c569t⟩
theorem c569tl_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tl.values = true := by
  decide +kernel
theorem c569tr_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tr.values = true := by
  decide +kernel
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c569tl c569tr (by decide +kernel) c569tl_closed c569tr_closed
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 2412641367
noncomputable def c570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf333c0fef0c8c3e03cc3c100cb00c000000c0004c32
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c570t⟩
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  decide +kernel
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 2412641567
noncomputable def c571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff20fc8ff233c8032f0cbcf200043fccff00fc000303cc3f03c1
noncomputable def c571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33c3f3333c3cffff83fe3ff8cfef0f80fef3f80f3
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c571t⟩
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tl.values = true := by
  decide +kernel
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tr.values = true := by
  decide +kernel
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 3692649207
noncomputable def c572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf03cf0f303fbc3230fb0fec0373c13f0700100000010f04032
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c572t⟩
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 1) c572t.values = true := by
  decide +kernel
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 3692689207
noncomputable def c573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccccff0c8c3e03f800dc0340010000c000f04032
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c573t⟩
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  decide +kernel
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 3692729207
noncomputable def c574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf73c13f070010000c0000043c1
noncomputable def c574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c0f3c3cc0fe00cbc3230fb0fe
noncomputable def c574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c574tl c574tr
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c574t⟩
theorem c574tl_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tl.values = true := by
  decide +kernel
theorem c574tr_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tr.values = true := by
  decide +kernel
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c574tl c574tr (by decide +kernel) c574tl_closed c574tr_closed
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 8812641247
noncomputable def c575tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x35471fb6a64001c7eda9909471fb6a64751c7eda99354d00f6a4c0000000040094d00f6a4c753403da93000200f6a64
noncomputable def c575tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x12964c5ce40005931711000164c5ce4000000220103a803d99a28ea00f6668a6a803d99a00000131201
noncomputable def c575tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19865233000) c575tlll c575tllr
noncomputable def c575tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d4d1ecc551751c7b315475471ecc55125347b315440071ecc551a3a964c5ce69aa593173900087b315449471ecc551
noncomputable def c575tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa6a964c5da40ea5931769a3a964c5da68ea00fdd590128001f5669aa0007d5903a803f756404a5931769
noncomputable def c575tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3662834091345) c575tlrl c575tlrr
noncomputable def c575tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 62907422521) c575tll c575tlr
noncomputable def c575trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28ec80f69a6d534000267804c80009a603b203da69a9a9800099e26660000e0a9a980003820008000122894d000099e
noncomputable def c575trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd51c7b273189471ec9cc6751c7b273180020009cc6039403d92ca8e500f64b2a69403d92c80071ec9cc6
noncomputable def c575trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18523055282) c575trll c575trlr
noncomputable def c575trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x25347b262add471ec98abd51c7b262ac0071ec98ab7534001e7d8000000989300087b262ac9471ec98ab
noncomputable def c575trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa3b203f6d3f54d0007b4f03b203f6d3c94d0007b4fd5347b262ae9a98007b4f0132001ed3dd4d0007b4f
noncomputable def c575trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2013566638251) c575trrl c575trrr
noncomputable def c575tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2034069700314) c575trl c575trr
noncomputable def c575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3657567306626) c575tl c575tr
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x7e80f63d9200240038000), (unpackWindows 17 3 5 0x6a9a75344a6a8ec81d901334d528ea01d401294d4f5473a8e251c00380020000), c575t⟩
theorem c575tlll_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tlll.values = true := by
  decide +kernel
theorem c575tllr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tllr.values = true := by
  decide +kernel
theorem c575tll_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19865233000) c575tlll c575tllr (by decide +kernel) c575tlll_closed c575tllr_closed
theorem c575tlrl_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tlrl.values = true := by
  decide +kernel
theorem c575tlrr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tlrr.values = true := by
  decide +kernel
theorem c575tlr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3662834091345) c575tlrl c575tlrr (by decide +kernel) c575tlrl_closed c575tlrr_closed
theorem c575tl_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 62907422521) c575tll c575tlr (by decide +kernel) c575tll_closed c575tlr_closed
theorem c575trll_closed : every (GhostNGram.checkLocal c575M c575S 2) c575trll.values = true := by
  decide +kernel
theorem c575trlr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575trlr.values = true := by
  decide +kernel
theorem c575trl_closed : every (GhostNGram.checkLocal c575M c575S 2) c575trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18523055282) c575trll c575trlr (by decide +kernel) c575trll_closed c575trlr_closed
theorem c575trrl_closed : every (GhostNGram.checkLocal c575M c575S 2) c575trrl.values = true := by
  decide +kernel
theorem c575trrr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575trrr.values = true := by
  decide +kernel
theorem c575trr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2013566638251) c575trrl c575trrr (by decide +kernel) c575trrl_closed c575trrr_closed
theorem c575tr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2034069700314) c575trl c575trr (by decide +kernel) c575trl_closed c575trr_closed
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 2) c575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3657567306626) c575tl c575tr (by decide +kernel) c575tl_closed c575tr_closed
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 8812641287
noncomputable def c576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333cc3e03f80f30f04032000030c0007c32
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c576t⟩
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  decide +kernel
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 8812641327
noncomputable def c577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff2fccbcf2f0c83c100c8332fc3030c3c30c0c000000cf030001
noncomputable def c577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333fffe03cfccf0ff8cfef3fbf3ef0f8f3e03f8ffe
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c577t⟩
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tl.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tr.values = true := by
  decide +kernel
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 8812641347
noncomputable def c578tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3c8fcf23c0c8033203cc80c0100f040f0c00000030c000040032
noncomputable def c578tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0ff3c00f3033cc30cf0fcf800fe3ffc8303e0ccf80cfe
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c578t⟩
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tl.values = true := by
  decide +kernel
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tr.values = true := by
  decide +kernel
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 2) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 8812641367
noncomputable def c579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfbcf2ffc8f32f0c8332fcc803200043c13c300000c0030cfc30c32
noncomputable def c579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcf033fffe03ccccf0ff8cfef3fbf3ef0f8f3e03f8ffe
noncomputable def c579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c579tl c579tr
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c579t⟩
theorem c579tl_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tl.values = true := by
  decide +kernel
theorem c579tr_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tr.values = true := by
  decide +kernel
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c579tl c579tr (by decide +kernel) c579tl_closed c579tr_closed
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 8812641387
noncomputable def c580tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f04f0cfc300013033c0c0000300003030c
noncomputable def c580tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfbcf23fcbff23ccbf3230cbc320cc8cf2
noncomputable def c580tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c580tll c580tlr
noncomputable def c580trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffbcfe0ff8ffefcf80fef0f833e3cf8cfe
noncomputable def c580trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcff03c0cf03cc00f303cccf
noncomputable def c580tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c580trl c580trr
noncomputable def c580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c580tl c580tr
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c580t⟩
theorem c580tll_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tll.values = true := by
  decide +kernel
theorem c580tlr_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tlr.values = true := by
  decide +kernel
theorem c580tl_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c580tll c580tlr (by decide +kernel) c580tll_closed c580tlr_closed
theorem c580trl_closed : every (GhostNGram.checkLocal c580M c580S 1) c580trl.values = true := by
  decide +kernel
theorem c580trr_closed : every (GhostNGram.checkLocal c580M c580S 1) c580trr.values = true := by
  decide +kernel
theorem c580tr_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c580trl c580trr (by decide +kernel) c580trl_closed c580trr_closed
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c580tl c580tr (by decide +kernel) c580tl_closed c580tr_closed
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part018

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part018
noncomputable def c581M : Machine 4 := unpackMachine4 8812641467
noncomputable def c581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff2f3c8ff2fccbc320cc8cf20f07f3c000433c00003003cf0032
noncomputable def c581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333fffe03cfccf0ff8cfef3fbf3ef0f8f3e03f8ffe
noncomputable def c581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c581tl c581tr
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c581t⟩
theorem c581tl_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tl.values = true := by
  decide +kernel
theorem c581tr_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tr.values = true := by
  decide +kernel
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c581tl c581tr (by decide +kernel) c581tl_closed c581tr_closed
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 8812641527
noncomputable def c582tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcfcf00fc33f033c00000c00f00f3c
noncomputable def c582tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3200cbc320cc83013ff3ffc00043c1
noncomputable def c582tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c582tll c582tlr
noncomputable def c582trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe3cfbf3e03f8c3ef3c83f2ffcbc3e
noncomputable def c582trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3c0f30ff8ffefff83f3
noncomputable def c582tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c582trl c582trr
noncomputable def c582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c582tl c582tr
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c582t⟩
theorem c582tll_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tll.values = true := by
  decide +kernel
theorem c582tlr_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tlr.values = true := by
  decide +kernel
theorem c582tl_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c582tll c582tlr (by decide +kernel) c582tll_closed c582tlr_closed
theorem c582trl_closed : every (GhostNGram.checkLocal c582M c582S 1) c582trl.values = true := by
  decide +kernel
theorem c582trr_closed : every (GhostNGram.checkLocal c582M c582S 1) c582trr.values = true := by
  decide +kernel
theorem c582tr_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c582trl c582trr (by decide +kernel) c582trl_closed c582trr_closed
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c582tl c582tr (by decide +kernel) c582tl_closed c582tr_closed
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 8812641547
noncomputable def c583tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf040c01033040f3c000000f0000cf00001
noncomputable def c583tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc83cf23f3c830f23c0c8033203cc8f0f2
noncomputable def c583tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c583tll c583tlr
noncomputable def c583tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3c33cf03f3c30cf003cc0cf300f3c00fe03cf83f3e00cf83ff23ffc8303e0ccf80cfe
noncomputable def c583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c583tl c583tr
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c583t⟩
theorem c583tll_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tll.values = true := by
  decide +kernel
theorem c583tlr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tlr.values = true := by
  decide +kernel
theorem c583tl_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c583tll c583tlr (by decide +kernel) c583tll_closed c583tlr_closed
theorem c583tr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tr.values = true := by
  decide +kernel
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 2) c583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c583tl c583tr (by decide +kernel) c583tl_closed c583tr_closed
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 8812641567
noncomputable def c584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc8c3e03c8332fccbcf200c80010f04f3c000033cfcf3c32
noncomputable def c584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333c0f30fcfccf3ffbcfe0ff80fe3cfbf3e33fbffe
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c584t⟩
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tl.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tr.values = true := by
  decide +kernel
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 8812641587
noncomputable def c585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc8c3efccbc320ccbcf20f07f3c000433c00003003cf0032
noncomputable def c585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333c0f3033fccf3ffbcfe0ff80fe3cfbf3e33fbffe
noncomputable def c585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c585tl c585tr
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c585t⟩
theorem c585tl_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tl.values = true := by
  decide +kernel
theorem c585tr_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tr.values = true := by
  decide +kernel
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c585tl c585tr (by decide +kernel) c585tl_closed c585tr_closed
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 10092689207
noncomputable def c586tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff323c3c8fc323c0c80c323ccc8030d03c340001000000c0000f040032
noncomputable def c586tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf0ff3c30cf033f800f30f33c333e0fcf8303e3cfc8fff20f0f800fe
noncomputable def c586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c586tl c586tr
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c586t⟩
theorem c586tl_closed : every (GhostNGram.checkLocal c586M c586S 2) c586tl.values = true := by
  decide +kernel
theorem c586tr_closed : every (GhostNGram.checkLocal c586M c586S 2) c586tr.values = true := by
  decide +kernel
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 2) c586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c586tl c586tr (by decide +kernel) c586tl_closed c586tr_closed
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 10092729207
noncomputable def c587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3333fc3230f80fe0f0433d0000cc00004032
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c587t⟩
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  decide +kernel
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 11372641207
noncomputable def c588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f833effcbcf23fc8c3efccbc320cc83c1000000100c8cf2
noncomputable def c588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fccf03ccccf0f3c3fe3ff8cfefcf80fef3fbffe
noncomputable def c588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c588tl c588tr
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c588t⟩
theorem c588tl_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tl.values = true := by
  decide +kernel
theorem c588tr_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tr.values = true := by
  decide +kernel
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c588tl c588tr (by decide +kernel) c588tl_closed c588tr_closed
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 12652641207
noncomputable def c589tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccbc320cc8f320f0403200000010304c32
noncomputable def c589tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ef0f833e3cf803ef3c8ff2ffc8c3e
noncomputable def c589tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c589tll c589tlr
noncomputable def c589trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c33303cc00f3ffbffe33fbcfe0ff8033
noncomputable def c589trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cf0c3cf0ffc3cccf
noncomputable def c589tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15375) c589trl c589trr
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c589t⟩
theorem c589tll_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tll.values = true := by
  decide +kernel
theorem c589tlr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tlr.values = true := by
  decide +kernel
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c589tll c589tlr (by decide +kernel) c589tll_closed c589tlr_closed
theorem c589trl_closed : every (GhostNGram.checkLocal c589M c589S 1) c589trl.values = true := by
  decide +kernel
theorem c589trr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589trr.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15375) c589trl c589trr (by decide +kernel) c589trl_closed c589trr_closed
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 15212641247
noncomputable def c590tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff073c13f070010003c0c00043c1
noncomputable def c590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff0f333ff0fef0c8c3e03f80f3
noncomputable def c590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c590tl c590tr
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c590t⟩
theorem c590tl_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tl.values = true := by
  decide +kernel
theorem c590tr_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tr.values = true := by
  decide +kernel
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c590tl c590tr (by decide +kernel) c590tl_closed c590tr_closed
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 15212641287
noncomputable def c591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff040320f073c13f070013307c0c0000c0c0007cc1
noncomputable def c591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcffc3cc0ffc3ff0fec0ccc3ef0cb03e03f80f3
noncomputable def c591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c591tl c591tr
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c591t⟩
theorem c591tl_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tl.values = true := by
  decide +kernel
theorem c591tr_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tr.values = true := by
  decide +kernel
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c591tl c591tr (by decide +kernel) c591tl_closed c591tr_closed
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 15212641327
noncomputable def c592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cccfff0c8c3e03f80010f04c0c000000cf030032
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c592t⟩
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  decide +kernel
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 15212641527
noncomputable def c593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32f0c8301fff00010f07cfc0ff3c3c00003c033f0ffc
noncomputable def c593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fc0f33ffbffe0fcccfef3fbc3e0fc8c3e03f83fe
noncomputable def c593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c593tl c593tr
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c593t⟩
theorem c593tl_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tl.values = true := by
  decide +kernel
theorem c593tr_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tr.values = true := by
  decide +kernel
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c593tl c593tr (by decide +kernel) c593tl_closed c593tr_closed
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 16492729207
noncomputable def c594t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fc0fef0c8c3e03ccc3df0f40010003c000f04032
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c594t⟩
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 1) c594t.values = true := by
  decide +kernel
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 21612641227
noncomputable def c595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cccfff0c8c3e03f80010f040cc000000c0f30032
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c595t⟩
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  decide +kernel
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 21612641267
noncomputable def c596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc3e03f80f30f0403200003cc0007c32
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c596t⟩
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  decide +kernel
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 21612641327
noncomputable def c597tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3030c3c30c0c00003000033c0c
noncomputable def c597tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccbc320cc83c13f33fcc0004032
noncomputable def c597tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c597tll c597tlr
noncomputable def c597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffc0f33ffbffe33ffcfe03f8cfe3cfbff230fbc3efcf83fe
noncomputable def c597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c597tl c597tr
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c597t⟩
theorem c597tll_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tll.values = true := by
  decide +kernel
theorem c597tlr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tlr.values = true := by
  decide +kernel
theorem c597tl_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c597tll c597tlr (by decide +kernel) c597tll_closed c597tlr_closed
theorem c597tr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tr.values = true := by
  decide +kernel
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c597tl c597tr (by decide +kernel) c597tl_closed c597tr_closed
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 21612641367
noncomputable def c598tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3200043010f04fcc00003c00f33fcc
noncomputable def c598tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc83f23fc8cf20ccbf3203cbcf2
noncomputable def c598tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c598tll c598tlr
noncomputable def c598trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff8cfef3fbf3ef0f833e3cf80fe
noncomputable def c598trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfffff80f30fcfcff
noncomputable def c598tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c598trl c598trr
noncomputable def c598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c598tl c598tr
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c598t⟩
theorem c598tll_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tll.values = true := by
  decide +kernel
theorem c598tlr_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tlr.values = true := by
  decide +kernel
theorem c598tl_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c598tll c598tlr (by decide +kernel) c598tll_closed c598tlr_closed
theorem c598trl_closed : every (GhostNGram.checkLocal c598M c598S 1) c598trl.values = true := by
  decide +kernel
theorem c598trr_closed : every (GhostNGram.checkLocal c598M c598S 1) c598trr.values = true := by
  decide +kernel
theorem c598tr_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c598trl c598trr (by decide +kernel) c598trl_closed c598trr_closed
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c598tl c598tr (by decide +kernel) c598tl_closed c598tr_closed
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 21612641387
noncomputable def c599tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc040c13f33fcc0004cccf3303c000000c003303cc
noncomputable def c599tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f23fc80f233cbcf20cc8f3200c8c32f0cbf32
noncomputable def c599tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c599tll c599tlr
noncomputable def c599trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffbffe33fbcfe0ff8f3efcfbc3e00f8c3e0cf80fe
noncomputable def c599trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3cfff3f03cc3f30cfc0ff
noncomputable def c599tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c599trl c599trr
noncomputable def c599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c599tl c599tr
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c599t⟩
theorem c599tll_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tll.values = true := by
  decide +kernel
theorem c599tlr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tlr.values = true := by
  decide +kernel
theorem c599tl_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c599tll c599tlr (by decide +kernel) c599tll_closed c599tlr_closed
theorem c599trl_closed : every (GhostNGram.checkLocal c599M c599S 1) c599trl.values = true := by
  decide +kernel
theorem c599trr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599trr.values = true := by
  decide +kernel
theorem c599tr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c599trl c599trr (by decide +kernel) c599trl_closed c599trr_closed
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 1) c599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c599tl c599tr (by decide +kernel) c599tl_closed c599tr_closed
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 21612641467
noncomputable def c600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0f333fccfef0f80fef3fbc320f04032fff00000ff0ffc0004c3e
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c600t⟩
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  decide +kernel
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 21612641487
noncomputable def c601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc3e03f80f30f0403200003fc0007c32
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c601t⟩
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  decide +kernel
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 21612641527
noncomputable def c602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c83f20f04032f0cbffc00043fc00003c03ff0301
noncomputable def c602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffffe03cc3f3f3f83fef0f80fe33f8ffe
noncomputable def c602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c602tl c602tr
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c602t⟩
theorem c602tl_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tl.values = true := by
  decide +kernel
theorem c602tr_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tr.values = true := by
  decide +kernel
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c602tl c602tr (by decide +kernel) c602tl_closed c602tr_closed
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 21612641567
noncomputable def c603tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8032f0c83f2fff000100003fc3ff03c1
noncomputable def c603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0f30fcccff0ff8ffe03f8cfef3fbffe
noncomputable def c603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c603tl c603tr
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c603t⟩
theorem c603tl_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tl.values = true := by
  decide +kernel
theorem c603tr_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tr.values = true := by
  decide +kernel
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 1) c603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c603tl c603tr (by decide +kernel) c603tl_closed c603tr_closed
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 21612641587
noncomputable def c604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f230fbc320f0403203cbffc00043fc00003c03ff0301
noncomputable def c604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff0fcccff0ffcffefffbcfe03f8cfe0ff80f3
noncomputable def c604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c604tl c604tr
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c604t⟩
theorem c604tl_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tl.values = true := by
  decide +kernel
theorem c604tr_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tr.values = true := by
  decide +kernel
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c604tl c604tr (by decide +kernel) c604tl_closed c604tr_closed
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 22892689207
noncomputable def c605tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc80fcd000c8f0320300403c1000000f000000403cd
noncomputable def c605tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff003cc0cf30c3fc00fe3ffc8303e0fcf80cfe
noncomputable def c605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c605tl c605tr
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c605t⟩
theorem c605tl_closed : every (GhostNGram.checkLocal c605M c605S 2) c605tl.values = true := by
  decide +kernel
theorem c605tr_closed : every (GhostNGram.checkLocal c605M c605S 2) c605tr.values = true := by
  decide +kernel
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 2) c605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c605tl c605tr (by decide +kernel) c605tl_closed c605tr_closed
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 24172641207
noncomputable def c606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0f333fcffef3f83fefff80fe30fbc3e00c800000043c1f0c8cfe
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c606t⟩
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  decide +kernel
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 25452641207
noncomputable def c607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fbc3e03f8cfe00cbc3200000010f04c3e
noncomputable def c607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc3f33ffbffe03cccff
noncomputable def c607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c607tl c607tr
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c607t⟩
theorem c607tl_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tl.values = true := by
  decide +kernel
theorem c607tr_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tr.values = true := by
  decide +kernel
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c607tl c607tr (by decide +kernel) c607tl_closed c607tr_closed
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 2415857207
noncomputable def c608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccc0f03f8032c0c80f303343c10034001000300030043cd
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c608t⟩
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  decide +kernel
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 2415865207
noncomputable def c609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccc0fc0c80fe03cc3c10f3400100030003004032
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c609t⟩
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  decide +kernel
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 2415889207
noncomputable def c610tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf340fcd030043f0100f04cfc0000040f0000000c00030f003001
noncomputable def c610tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c3f0f0c3cc0cf30ffcc00fe033f8c3f2300c80f3233fc800f3
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c610t⟩
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tl.values = true := by
  decide +kernel
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tr.values = true := by
  decide +kernel
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 2) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 2415905207
noncomputable def c611tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcd000c83f0100f0403cd33f00000100000c00030f003001
noncomputable def c611tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f0fc3c30f3033cc3ff3003f80cfe03cc8c3f233fc800f3
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c611t⟩
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tl.values = true := by
  decide +kernel
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tr.values = true := by
  decide +kernel
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 2) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 2415913207
noncomputable def c612tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3200f0403cd03f34300100000c000000040cc1
noncomputable def c612tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03c33f30ffcc00f303cf800fe03ccc30f3
noncomputable def c612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c612tl c612tr
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 2 3 2 0xc0), c612t⟩
theorem c612tl_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tl.values = true := by
  decide +kernel
theorem c612tr_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tr.values = true := by
  decide +kernel
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 2) c612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c612tl c612tr (by decide +kernel) c612tl_closed c612tr_closed
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 2415937207
noncomputable def c613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd0f07c3d33f4c0100030000007c01
noncomputable def c613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03cccf3f3cf0323ff7ffd00c80fe
noncomputable def c613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c613tl c613tr
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c613t⟩
theorem c613tl_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tl.values = true := by
  decide +kernel
theorem c613tr_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tr.values = true := by
  decide +kernel
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c613tl c613tr (by decide +kernel) c613tl_closed c613tr_closed
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 2415945207
noncomputable def c614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0f043fd3ff4c0100030000007c01
noncomputable def c614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33cfcf3303fcfec0c80fe33f80f3
noncomputable def c614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c614tl c614tr
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c614t⟩
theorem c614tl_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tl.values = true := by
  decide +kernel
theorem c614tr_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tr.values = true := by
  decide +kernel
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 1) c614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c614tl c614tr (by decide +kernel) c614tl_closed c614tr_closed
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 3695841207
noncomputable def c615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ccc0f03fb0fe03cf3c13f0700100000010f04032
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c615t⟩
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  decide +kernel
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 4975889207
noncomputable def c616tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf04001c004c010c0330000030003000f00
noncomputable def c616tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30320f373cd00c80cd3f0400dc0370cd
noncomputable def c616tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c616tll c616tlr
noncomputable def c616trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fe03fb0fe0ffb03ecccb0f2cfcb33e
noncomputable def c616trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333ccf33ccc0f3c3ccff3
noncomputable def c616tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c616trl c616trr
noncomputable def c616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c616tl c616tr
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c616t⟩
theorem c616tll_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tll.values = true := by
  decide +kernel
theorem c616tlr_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tlr.values = true := by
  decide +kernel
theorem c616tl_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c616tll c616tlr (by decide +kernel) c616tll_closed c616tlr_closed
theorem c616trl_closed : every (GhostNGram.checkLocal c616M c616S 1) c616trl.values = true := by
  decide +kernel
theorem c616trr_closed : every (GhostNGram.checkLocal c616M c616S 1) c616trr.values = true := by
  decide +kernel
theorem c616tr_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c616trl c616trr (by decide +kernel) c616trl_closed c616trr_closed
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 1) c616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c616tl c616tr (by decide +kernel) c616tl_closed c616tr_closed
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 4975969207
noncomputable def c617tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x301cc04fc0000700133003c000000c0c3033c0
noncomputable def c617tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cb0fd0ff73fd0cf733d0f073c13f040fd
noncomputable def c617tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c617tll c617tlr
noncomputable def c617trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fecffb33e03fb0fe0fcb3f2ccc80f2c3cb03e
noncomputable def c617trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3cff3303cf0f33cc3f33ccc0f3c3cf3f3
noncomputable def c617tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c617trl c617trr
noncomputable def c617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c617tl c617tr
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c617t⟩
theorem c617tll_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tll.values = true := by
  decide +kernel
theorem c617tlr_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tlr.values = true := by
  decide +kernel
theorem c617tl_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c617tll c617tlr (by decide +kernel) c617tll_closed c617tlr_closed
theorem c617trl_closed : every (GhostNGram.checkLocal c617M c617S 1) c617trl.values = true := by
  decide +kernel
theorem c617trr_closed : every (GhostNGram.checkLocal c617M c617S 1) c617trr.values = true := by
  decide +kernel
theorem c617tr_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c617trl c617trr (by decide +kernel) c617trl_closed c617trr_closed
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 1) c617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c617tl c617tr (by decide +kernel) c617tl_closed c617tr_closed
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 6255889207
noncomputable def c618tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf073c1c304c010304cc100073003c00c0000030000c03001
noncomputable def c618tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303e0cfb332c0c833200f83cdcf340cd003700dc334032
noncomputable def c618tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c618tll c618tlr
noncomputable def c618trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cc3f303cf3333ccf0f330cc033c0cc3fe03fb0fecff8333
noncomputable def c618trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cf3f3cccf033f0cf0f3c30fcc3f00f3fcc00f303cf0f
noncomputable def c618tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c618trl c618trr
noncomputable def c618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c618tl c618tr
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c618t⟩
theorem c618tll_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tll.values = true := by
  decide +kernel
theorem c618tlr_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tlr.values = true := by
  decide +kernel
theorem c618tl_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c618tll c618tlr (by decide +kernel) c618tll_closed c618tlr_closed
theorem c618trl_closed : every (GhostNGram.checkLocal c618M c618S 1) c618trl.values = true := by
  decide +kernel
theorem c618trr_closed : every (GhostNGram.checkLocal c618M c618S 1) c618trr.values = true := by
  decide +kernel
theorem c618tr_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c618trl c618trr (by decide +kernel) c618trl_closed c618trr_closed
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c618tl c618tr (by decide +kernel) c618tl_closed c618tr_closed
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 6255969207
noncomputable def c619tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc103070c1cc070010c04f013f003c0cf030c000000c03300001
noncomputable def c619tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3e0fcb3f203c80320ccb0f20ff40fdc3f433dcf04fc1ccf73fd
noncomputable def c619tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c619tll c619tlr
noncomputable def c619trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf303cf0f3ccccc330cccf3300cc3fecff80fe0cfb33ec3fb033
noncomputable def c619trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf3cfcf333c0cfc33c3cfcc3cc0f0c3c00fcfccff3c03cf0f
noncomputable def c619tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c619trl c619trr
noncomputable def c619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c619tl c619tr
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c619t⟩
theorem c619tll_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tll.values = true := by
  decide +kernel
theorem c619tlr_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tlr.values = true := by
  decide +kernel
theorem c619tl_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c619tll c619tlr (by decide +kernel) c619tll_closed c619tlr_closed
theorem c619trl_closed : every (GhostNGram.checkLocal c619M c619S 1) c619trl.values = true := by
  decide +kernel
theorem c619trr_closed : every (GhostNGram.checkLocal c619M c619S 1) c619trr.values = true := by
  decide +kernel
theorem c619tr_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c619trl c619trr (by decide +kernel) c619trl_closed c619trr_closed
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 1) c619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c619tl c619tr (by decide +kernel) c619tl_closed c619tr_closed
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 8815841227
noncomputable def c620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fe03cc3c1000000c0004032
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c620t⟩
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 1) c620t.values = true := by
  decide +kernel
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 8815841247
noncomputable def c621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fe03cc3c1000000c0004032
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c621t⟩
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 1) c621t.values = true := by
  decide +kernel
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 8815841267
noncomputable def c622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fe03cc3c1000000c0004032
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c622t⟩
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 1) c622t.values = true := by
  decide +kernel
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 8815841327
noncomputable def c623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fe03cc3c1000000c0004032
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c623t⟩
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 1) c623t.values = true := by
  decide +kernel
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 8815841347
noncomputable def c624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fe03cc3c1000000c0004032
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c624t⟩
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 1) c624t.values = true := by
  decide +kernel
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 8815841367
noncomputable def c625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fe03cc3c1000000c0004032
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c625t⟩
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 1) c625t.values = true := by
  decide +kernel
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 8815841467
noncomputable def c626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3c0cf03ccf3203f8c0f30c83c100c803c00003000004332
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c626t⟩
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 1) c626t.values = true := by
  decide +kernel
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 8815841527
noncomputable def c627tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3320c043c100c833c00000c000f0001
noncomputable def c627tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333c0f30fc80fe0ff83f3
noncomputable def c627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c627tl c627tr
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c627t⟩
theorem c627tl_closed : every (GhostNGram.checkLocal c627M c627S 1) c627tl.values = true := by
  decide +kernel
theorem c627tr_closed : every (GhostNGram.checkLocal c627M c627S 1) c627tr.values = true := by
  decide +kernel
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 1) c627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c627tl c627tr (by decide +kernel) c627tl_closed c627tr_closed
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 8815841567
noncomputable def c628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cf0f333c3f30ff80f3303c0f200c8332000400000f033c0f040fe
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c628t⟩
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 1) c628t.values = true := by
  decide +kernel
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 8815841587
noncomputable def c629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fe03cc3c1000003c0004032
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c629t⟩
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 1) c629t.values = true := by
  decide +kernel
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 10095849207
noncomputable def c630t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fe03cc00d00000010f04032
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c630t⟩
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 1) c630t.values = true := by
  decide +kernel
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 10095929207
noncomputable def c631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00c80fe03cc3c10000c00000403d
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c631t⟩
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 1) c631t.values = true := by
  decide +kernel
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 15215857207
noncomputable def c632t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ccc3fc3f803203f80f33f043c1cf040010003c00c004c0d
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c632t⟩
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  decide +kernel
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 15215865207
noncomputable def c633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccc3fc0c80fe03ccc0d0f340010003c000f04032
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c633t⟩
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 1) c633t.values = true := by
  decide +kernel
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 15215873207
noncomputable def c634tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc034c0d3f043c1cf0400dc3070010307c000000c000004cc1
noncomputable def c634tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30fc0f3c0ccc33c3cc0fec3f803ec334032c0f8033
noncomputable def c634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c634tl c634tr
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c634t⟩
theorem c634tl_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tl.values = true := by
  decide +kernel
theorem c634tr_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tr.values = true := by
  decide +kernel
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 1) c634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c634tl c634tr (by decide +kernel) c634tl_closed c634tr_closed
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 15215897207
noncomputable def c635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03203f80f30f0400d0003c000004c0d
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c635t⟩
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 1) c635t.values = true := by
  decide +kernel
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 15215905207
noncomputable def c636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd0f04c0d3c37cc00003c00fc00001
noncomputable def c636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc0f330fcc330cc803e03f8f33
noncomputable def c636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c636tl c636tr
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c636t⟩
theorem c636tl_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tl.values = true := by
  decide +kernel
theorem c636tr_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tr.values = true := by
  decide +kernel
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 1) c636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c636tl c636tr (by decide +kernel) c636tl_closed c636tr_closed
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 15215913207
noncomputable def c637tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcd000c800cd00034300d00f3400c103304f0000000030000000403c1
noncomputable def c637tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0c0fc33f3003cc30f30ffcc303300ccc00fe00cf80f3e000cc0f33
noncomputable def c637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c637tl c637tr
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c637t⟩
theorem c637tl_closed : every (GhostNGram.checkLocal c637M c637S 2) c637tl.values = true := by
  decide +kernel
theorem c637tr_closed : every (GhostNGram.checkLocal c637M c637S 2) c637tr.values = true := by
  decide +kernel
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 2) c637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c637tl c637tr (by decide +kernel) c637tl_closed c637tr_closed
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 15215929207
noncomputable def c638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00c80fe03cc3c10003c000004c3d
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c638t⟩
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 1) c638t.values = true := by
  decide +kernel
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 15215937207
noncomputable def c639tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd30f7c3d33f7c010003c0000043c1
noncomputable def c639tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03cccf3f3cf0323ff7ffd00c80fe
noncomputable def c639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c639tl c639tr
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c639t⟩
theorem c639tl_closed : every (GhostNGram.checkLocal c639M c639S 1) c639tl.values = true := by
  decide +kernel
theorem c639tr_closed : every (GhostNGram.checkLocal c639M c639S 1) c639tr.values = true := by
  decide +kernel
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 1) c639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c639tl c639tr (by decide +kernel) c639tl_closed c639tr_closed
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 15215953207
noncomputable def c640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff0cc03203f80f333f4c3df0f40010003c000f07cfd
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c640t⟩
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 1) c640t.values = true := by
  decide +kernel
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 15215977207
noncomputable def c641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03203f80f30f04c3d0003c0000040fd
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c641t⟩
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 1) c641t.values = true := by
  decide +kernel
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 15215985207
noncomputable def c642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00c80fe03cc3c10003c000004c3d
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c642t⟩
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 1) c642t.values = true := by
  decide +kernel
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 21615841227
noncomputable def c643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00c80fe03cc001000000c03303c1
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c643t⟩
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 1) c643t.values = true := by
  decide +kernel
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 21615841287
noncomputable def c644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c83010f0403203303cc00000c00f00001
noncomputable def c644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3ff0fcc03f03f83fe03ccc3f
noncomputable def c644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c644tl c644tr
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c644t⟩
theorem c644tl_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tl.values = true := by
  decide +kernel
theorem c644tr_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tr.values = true := by
  decide +kernel
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 1) c644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c644tl c644tr (by decide +kernel) c644tl_closed c644tr_closed
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 21615841327
noncomputable def c645t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfc33203f80f300043c100003000330032
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c645t⟩
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 1) c645t.values = true := by
  decide +kernel
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 21615841347
noncomputable def c646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fc0f303f83fe0fcc0f20f04032000400003303cc0c043f2
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c646t⟩
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 1) c646t.values = true := by
  decide +kernel
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 21615841367
noncomputable def c647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc0fe03ccc3f0f0403200000cc0004332
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c647t⟩
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 1) c647t.values = true := by
  decide +kernel
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 21615841487
noncomputable def c648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fe03cc3c100000fc0004032
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c648t⟩
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 1) c648t.values = true := by
  decide +kernel
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 21615841527
noncomputable def c649tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc83010f043fc00003c003f0001
noncomputable def c649tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fc0f30fc80fe0ff83f3
noncomputable def c649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c649tl c649tr
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c649t⟩
theorem c649tl_closed : every (GhostNGram.checkLocal c649M c649S 1) c649tl.values = true := by
  decide +kernel
theorem c649tr_closed : every (GhostNGram.checkLocal c649M c649S 1) c649tr.values = true := by
  decide +kernel
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 1) c649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c649tl c649tr (by decide +kernel) c649tl_closed c649tr_closed
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 21615841547
noncomputable def c650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fe03cc3c100000fc0004032
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c650t⟩
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 1) c650t.values = true := by
  decide +kernel
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 21615841567
noncomputable def c651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fcc3fe03ccc3f0fc83c100c83fc00000fc00040fe
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c651t⟩
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  decide +kernel
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 21615841587
noncomputable def c652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3f30ff80f330fc3c100c83fc00000fc00040fe
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c652t⟩
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 1) c652t.values = true := by
  decide +kernel
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 24175841207
noncomputable def c653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03f80f30f040000004032
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c653t⟩
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 1) c653t.values = true := by
  decide +kernel
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 25455841207
noncomputable def c654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff0fccc3f33fc0fe0ff83c1000000100c80f3
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c654t⟩
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 1) c654t.values = true := by
  decide +kernel
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part018
