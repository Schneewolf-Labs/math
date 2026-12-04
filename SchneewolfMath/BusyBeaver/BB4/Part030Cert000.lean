import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part030
noncomputable def c0M : Machine 4 := unpackMachine4 718851207
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33300380330cf4f0100f40323004cc00004f000000c000300301
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 718859267
noncomputable def c1tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f4032f3070c1330403df0070013004c0c0000c0000040c1
noncomputable def c1tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f300cf30e3c3b033303800ec03b33230c83323cc830e
noncomputable def c1t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1tl c1tr
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1t⟩
theorem c1tl_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tl.values = true := by
  decide +kernel
theorem c1tr_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tr.values = true := by
  decide +kernel
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1tl c1tr (by decide +kernel) c1tl_closed c1tr_closed
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 718859287
noncomputable def c2tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f4032f3070c1330403df0070013004c0c0000c0000040c1
noncomputable def c2tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f300cf30e3c3b033303800ec03b33230c83323cc830e
noncomputable def c2t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2tl c2tr
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2t⟩
theorem c2tl_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tl.values = true := by
  decide +kernel
theorem c2tr_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tr.values = true := by
  decide +kernel
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2tl c2tr (by decide +kernel) c2tl_closed c2tr_closed
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 718859467
noncomputable def c3tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c8032c0c803d3307cc1c0f40c13007c0100040003000c3cc0070c1
noncomputable def c3tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303cff0ecc38f0e00cfc0ec038c0efcc8332ccc8f32003830e
noncomputable def c3t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3tl c3tr
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3t⟩
theorem c3tl_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tl.values = true := by
  decide +kernel
theorem c3tr_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tr.values = true := by
  decide +kernel
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3tl c3tr (by decide +kernel) c3tl_closed c3tr_closed
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 21198867207
noncomputable def c4tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4c010c04f010300cc00000c003c00001
noncomputable def c4tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc0330ccc03f03c800e0cf4f3d00c80ce
noncomputable def c4t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c4tl c4tr
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c4t⟩
theorem c4tl_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tl.values = true := by
  decide +kernel
theorem c4tr_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tr.values = true := by
  decide +kernel
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c4tl c4tr (by decide +kernel) c4tl_closed c4tr_closed
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 718875227
noncomputable def c5t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc03d00c800e303000100030003000c01
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c5t⟩
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  decide +kernel
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 718875247
noncomputable def c6tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb032f00403dc0f4001c004c0c0000c00f030c01
noncomputable def c6tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cf03303cf0f3303bc0ef0c800ec038033
noncomputable def c6t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c6tl c6tr
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c6t⟩
theorem c6tl_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tl.values = true := by
  decide +kernel
theorem c6tr_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tr.values = true := by
  decide +kernel
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c6tl c6tr (by decide +kernel) c6tl_closed c6tr_closed
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 718875267
noncomputable def c7tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb032f00403dc0f4001c004c0c0000c00f030c01
noncomputable def c7tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cf03303cf0f3303bc0ef0c800ec038033
noncomputable def c7t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c7tl c7tr
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c7t⟩
theorem c7tl_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tl.values = true := by
  decide +kernel
theorem c7tr_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tr.values = true := by
  decide +kernel
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c7tl c7tr (by decide +kernel) c7tl_closed c7tr_closed
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 718875287
noncomputable def c8tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb032f00403dc0f4001c004c0c0000c00f030c01
noncomputable def c8tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cf03303cf0f3303bc0ef0c800ec038033
noncomputable def c8t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c8tl c8tr
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c8t⟩
theorem c8tl_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tl.values = true := by
  decide +kernel
theorem c8tr_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tr.values = true := by
  decide +kernel
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c8tl c8tr (by decide +kernel) c8tl_closed c8tr_closed
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 718875447
noncomputable def c9tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb032f00403dc0f4001c004c3c0000c00f0f0c01
noncomputable def c9tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cf03303cf0f3303bc0ef0c800ec038033
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c9t⟩
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tl.values = true := by
  decide +kernel
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tr.values = true := by
  decide +kernel
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 718875467
noncomputable def c10tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb032f00403dc0f4001c004c3c0000c00f0f0c01
noncomputable def c10tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cf03303cf0f3303bc0ef0c800ec038033
noncomputable def c10t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c10tl c10tr
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c10t⟩
theorem c10tl_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tl.values = true := by
  decide +kernel
theorem c10tr_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tr.values = true := by
  decide +kernel
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c10tl c10tr (by decide +kernel) c10tl_closed c10tr_closed
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 21646835207
noncomputable def c11tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcce03c800e3cf4c3d0cf40320c0400130043c00000cc03f00f01
noncomputable def c11tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffccffff3c0fc0fff3cff3333cfc333f380330cccff3
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c11t⟩
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tl.values = true := by
  decide +kernel
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tr.values = true := by
  decide +kernel
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 8414827207
noncomputable def c12t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f30c800e303bc0100f40010000c003004032
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c12t⟩
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  decide +kernel
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 21214827207
noncomputable def c13tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc07c010c04f0103000010000c003c00c01
noncomputable def c13tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3038f0e00ccf3200f403230c800e
noncomputable def c13t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c13tl c13tr
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c13t⟩
theorem c13tl_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tl.values = true := by
  decide +kernel
theorem c13tr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tr.values = true := by
  decide +kernel
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c13tl c13tr (by decide +kernel) c13tl_closed c13tr_closed
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 734875227
noncomputable def c14t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc03d00c800e303000100030003000c01
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c14t⟩
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  decide +kernel
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 734875287
noncomputable def c15tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300f400010c004003d0c030f00c000003000cc003f00c
noncomputable def c15tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f3003cc30f33c3ccc033000c8000e000cfc033
noncomputable def c15t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c15tl c15tr
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c15t⟩
theorem c15tl_closed : every (GhostNGram.checkLocal c15M c15S 2) c15tl.values = true := by
  decide +kernel
theorem c15tr_closed : every (GhostNGram.checkLocal c15M c15S 2) c15tr.values = true := by
  decide +kernel
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 2) c15t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c15tl c15tr (by decide +kernel) c15tl_closed c15tr_closed
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 8542723207
noncomputable def c16t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e3038033f00403200000013004c32
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c16t⟩
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  decide +kernel
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 9822723207
noncomputable def c17t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e3038033f00403200000013004c32
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c17t⟩
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  decide +kernel
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 14942771207
noncomputable def c18t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f30c800e303bc0100340010000c003004032
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c18t⟩
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  decide +kernel
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 14942851207
noncomputable def c19tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc07c010c04f0103000010000c003c00c01
noncomputable def c19tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3038f0e00ccf3200f403230c800e
noncomputable def c19t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c19tl c19tr
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c19t⟩
theorem c19tl_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tl.values = true := by
  decide +kernel
theorem c19tr_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tr.values = true := by
  decide +kernel
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c19tl c19tr (by decide +kernel) c19tl_closed c19tr_closed
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 14942875207
noncomputable def c20t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf300fcc0e30c800e00cfc0100f40010000c003004032
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c20t⟩
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  decide +kernel
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 21342723207
noncomputable def c21tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc043013c04c0100000c00007c01
noncomputable def c21tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf0e00cc00e00c8c323cc8c0e
noncomputable def c21t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c21tl c21tr
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c21t⟩
theorem c21tl_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tl.values = true := by
  decide +kernel
theorem c21tr_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tr.values = true := by
  decide +kernel
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c21tl c21tr (by decide +kernel) c21tl_closed c21tr_closed
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 22622723207
noncomputable def c22tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc1fc040c13307c0100000013004f01
noncomputable def c22tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c38f0e00cc00e30c83323cc8c0e
noncomputable def c22t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c22tl c22tr
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c22t⟩
theorem c22tl_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tl.values = true := by
  decide +kernel
theorem c22tr_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tr.values = true := by
  decide +kernel
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c22tl c22tr (by decide +kernel) c22tl_closed c22tr_closed
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 23902731207
noncomputable def c23t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc00e30c80f2303bc01303400100030003004032
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c23t⟩
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  decide +kernel
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 23902811207
noncomputable def c24t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc00e30c80f2303bc0130f40010003c003004032
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c24t⟩
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  decide +kernel
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 1182731207
noncomputable def c25t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3300c80f20038c0100030000004c0d
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c25t⟩
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  decide +kernel
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 8862739207
noncomputable def c26t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003c00e30c80f2303bc01303700100000013004032
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c26t⟩
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  decide +kernel
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 21662739207
noncomputable def c27tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f01c304301cc04f01c004c0100000c00007c01
noncomputable def c27tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc00e3038f0e30c8f323034f0d00c80f2
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c27t⟩
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tl.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tr.values = true := by
  decide +kernel
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 1182747207
noncomputable def c28tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0f2033c8c032ccc340032003c8300dcc0343001000000001cc004330d
noncomputable def c28tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccf33330c0cf303300ccc0cce3333800ce00038c00e303380033
noncomputable def c28t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c28tl c28tr
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c28t⟩
theorem c28tl_closed : every (GhostNGram.checkLocal c28M c28S 2) c28tl.values = true := by
  decide +kernel
theorem c28tr_closed : every (GhostNGram.checkLocal c28M c28S 2) c28tr.values = true := by
  decide +kernel
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 2) c28t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c28tl c28tr (by decide +kernel) c28tl_closed c28tr_closed
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 8862819207
noncomputable def c29t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c0f20038c0ef004c3d00000013004032
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c29t⟩
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  decide +kernel
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 21662819207
noncomputable def c30tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc10c04f01fc04c0100000c00007c01
noncomputable def c30tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf0e00cc00e3cf403203c8c0e
noncomputable def c30t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c30tl c30tr
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c30t⟩
theorem c30tl_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tl.values = true := by
  decide +kernel
theorem c30tr_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tr.values = true := by
  decide +kernel
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c30tl c30tr (by decide +kernel) c30tl_closed c30tr_closed
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 2462835207
noncomputable def c31tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc8f0130f4f3d0004c0100000c00f00301
noncomputable def c31tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffccfcf3ffcc0330038cce3f3bc33
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c31t⟩
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tl.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tr.values = true := by
  decide +kernel
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 8862835207
noncomputable def c32tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8f3d00c8f0100000013004c3d
noncomputable def c32tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcf3ffcfc333338fce00cff33
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c32t⟩
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tl.values = true := by
  decide +kernel
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tr.values = true := by
  decide +kernel
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 15262835207
noncomputable def c33tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c800e0cf4f3d00c8c013c04fc00000cc00004c3d
noncomputable def c33tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff30cfccf3f3ccff3f0cc3330f38fce00cff33
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c33t⟩
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tl.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tr.values = true := by
  decide +kernel
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 21662835207
noncomputable def c34tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x323c04c3d3cf4c0100000c00004301
noncomputable def c34tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffccfcf3ffcc0330038cce3f3bc33
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c34t⟩
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tl.values = true := by
  decide +kernel
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tr.values = true := by
  decide +kernel
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 1182851427
noncomputable def c35t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe00ccc3d00c80f203f00010003c0030f0c01
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c35t⟩
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  decide +kernel
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 8549195207
noncomputable def c36t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc00f00f803230c8c3e0034c01f007c000000c000004c0d
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c36t⟩
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  decide +kernel
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 21349195207
noncomputable def c37tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc04f010004c01f007f000303c000000c003c03cc0
noncomputable def c37tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00f8c3e3cf803230c8c0df30400d3c34f32
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c37t⟩
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tl.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tr.values = true := by
  decide +kernel
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 23909195207
noncomputable def c38t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30f803303c803230c803e0034c01f007c000000c000004c0d
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c38t⟩
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  decide +kernel
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 25189195207
noncomputable def c39t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f00cc0f300f803230c8c3e0034c01f007c000000c000004c0d
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c39t⟩
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  decide +kernel
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 17829195207
noncomputable def c40t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30f803303c803230c803e0034c01f007c000000c000004c0d
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c40t⟩
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  decide +kernel
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 1061267287
noncomputable def c41tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0100f4f0c0004c013300fc00000c003c00c0c
noncomputable def c41tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf033cccf0f303c803e0cf4f3d00c80fe
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c41t⟩
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tl.values = true := by
  decide +kernel
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tr.values = true := by
  decide +kernel
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 1125267287
noncomputable def c42tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3304fc10004c013c04fc03030f000000c003300f0c
noncomputable def c42tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cf3f303fb033cccc0f200f8f3d30f433d00c833e
noncomputable def c42t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c42tl c42tr
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c42t⟩
theorem c42tl_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tl.values = true := by
  decide +kernel
theorem c42tr_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tr.values = true := by
  decide +kernel
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c42tl c42tr (by decide +kernel) c42tl_closed c42tr_closed
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 101275487
noncomputable def c43t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030c03d00c803e00f000100030003000c01
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c43t⟩
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  decide +kernel
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 741275227
noncomputable def c44t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc03d00c803e303000100030003000c01
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c44t⟩
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  decide +kernel
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 741275267
noncomputable def c45tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3d300f400010c00730010c030f00c000003000cc003f00c
noncomputable def c45tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3cc00f30c3ccf0f3000f8c03e000c8c032f00cbc03e
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c45t⟩
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tl.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tr.values = true := by
  decide +kernel
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 2) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 741275287
noncomputable def c46tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3dfc03000010c004300c000003000cc000f00c
noncomputable def c46tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f3003cc30f33c3ccc033f00f40032000fbc033
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c46t⟩
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tl.values = true := by
  decide +kernel
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tr.values = true := by
  decide +kernel
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 2) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 8549275207
noncomputable def c47tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc01fc03cc000043000000c00f000f00
noncomputable def c47tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30f8f3e03cc03200f4c3d3cf403e
noncomputable def c47t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c47tl c47tr
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c47t⟩
theorem c47tl_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tl.values = true := by
  decide +kernel
theorem c47tr_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tr.values = true := by
  decide +kernel
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c47tl c47tr (by decide +kernel) c47tl_closed c47tr_closed
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 9829275207
noncomputable def c48tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x301f3000013004f000000c00f003f00
noncomputable def c48tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30f8f3e03cc03200f4c3d3cf403e
noncomputable def c48t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c48tl c48tr
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c48t⟩
theorem c48tl_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tl.values = true := by
  decide +kernel
theorem c48tr_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tr.values = true := by
  decide +kernel
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c48tl c48tr (by decide +kernel) c48tl_closed c48tr_closed
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 11109275207
noncomputable def c49tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf013307cc00004c013c03f000000c00f000cc0
noncomputable def c49tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3033cc3e0cf8f3e00c833230f433d3cf403e
noncomputable def c49t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c49tl c49tr
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c49t⟩
theorem c49tl_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tl.values = true := by
  decide +kernel
theorem c49tr_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tr.values = true := by
  decide +kernel
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c49tl c49tr (by decide +kernel) c49tl_closed c49tr_closed
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 12389275207
noncomputable def c50tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3d00f4c3dfc07c013c07cc10007f00f303c000000c003c00c01
noncomputable def c50tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cccf03cc0330ccc30f30f8cf200f8c32fcf40323cc8f3e
noncomputable def c50t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c50tl c50tr
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c50t⟩
theorem c50tl_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tl.values = true := by
  decide +kernel
theorem c50tr_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tr.values = true := by
  decide +kernel
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c50tl c50tr (by decide +kernel) c50tl_closed c50tr_closed
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 21349275207
noncomputable def c51tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30043c0ff000013c03f000000c00f003cc0
noncomputable def c51tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3e3cf80f33cf40323c0403d30f403e
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c51t⟩
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tl.values = true := by
  decide +kernel
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tr.values = true := by
  decide +kernel
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 22629275207
noncomputable def c52tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0133040013f03fc03007f003303c000000c003c03cc0
noncomputable def c52tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303fc33e00f8c3e3cf8f3d00c8c3d3f0403d0cf4332
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c52t⟩
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tl.values = true := by
  decide +kernel
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tr.values = true := by
  decide +kernel
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 23909275207
noncomputable def c53t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc0f303fc03e00c83f230f8cfd00f4c3d00040003003c003004ffd
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c53t⟩
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  decide +kernel
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 2213275207
noncomputable def c54t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03200f80f30004c010003000300003d
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c54t⟩
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  decide +kernel
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 430731567
noncomputable def c55t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c03203c803e0004c01000300000f0c0d
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c55t⟩
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  decide +kernel
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 430747567
noncomputable def c56tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f00d000cb30010c034f00df00f0000100000003c300f03001
noncomputable def c56tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc00cc03ef00f830033c3cbf0f2f00c800f20c3c8003e
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c56t⟩
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tl.values = true := by
  decide +kernel
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tr.values = true := by
  decide +kernel
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 2) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 430755567
noncomputable def c57t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003300c03e00c80f2000cc01003403c0000c000004c0d
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c57t⟩
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  decide +kernel
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 750771387
noncomputable def c58t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc33303403200f80013007c000000c00003000d
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c58t⟩
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  decide +kernel
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 750771567
noncomputable def c59t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc03203c803e0004c010003c0000f0c0d
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c59t⟩
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  decide +kernel
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 8430795207
noncomputable def c60t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00c803e30ccc010003c000004c0d
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c60t⟩
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  decide +kernel
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 21230795207
noncomputable def c61t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc333ccc0323034f0d00f83010004c010300000f003f00f300f01
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c61t⟩
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  decide +kernel
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 750851267
noncomputable def c62t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3330f403200f80010003c000330c01
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c62t⟩
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  decide +kernel
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 750851387
noncomputable def c63tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc01f3000cc00040c00003c00fc00cc0
noncomputable def c63tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3300f8c330cccf3d3c04c3d0cf4032
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c63t⟩
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tl.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tr.values = true := by
  decide +kernel
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 750851467
noncomputable def c64t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f0f8c3300fbc3d00c8c3e3007cfc00040fc0003c0033f0c3d
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c64t⟩
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  decide +kernel
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 750851567
noncomputable def c65t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e30cc03233f4ffd0fc800130040fc0003c000ff0c3d
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c65t⟩
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  decide +kernel
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 750859267
noncomputable def c66tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f7c0fd0c0f4f3c1fcf07303d00f0400010c004f0cc00000f000fc33033c1
noncomputable def c66tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f3fcfcf3033ffcf830330cfcc3f3ecfcfbc03e03cc8003e03cf8ff3e
noncomputable def c66t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c66tl c66tr
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c66t⟩
theorem c66tl_closed : every (GhostNGram.checkLocal c66M c66S 2) c66tl.values = true := by
  decide +kernel
theorem c66tr_closed : every (GhostNGram.checkLocal c66M c66S 2) c66tr.values = true := by
  decide +kernel
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 2) c66t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c66tl c66tr (by decide +kernel) c66tl_closed c66tr_closed
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 4590875207
noncomputable def c67t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00c803e30ccc010003c000004c3d
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c67t⟩
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  decide +kernel
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 8430875207
noncomputable def c68t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf30ccf3300c8c3d3cf403e3007cc000043000003c00fc00f01
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c68t⟩
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  decide +kernel
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 9710875207
noncomputable def c69t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf30ccf3300c8c3d3cf403e0c040013007f000003c00f300f01
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c69t⟩
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  decide +kernel
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 16110875207
noncomputable def c70t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff00c803e30ccc010003c000004c3d
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c70t⟩
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  decide +kernel
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 17390875207
noncomputable def c71t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30ccc3ef0fbc3300c8c3df0f40010003c00300403e
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c71t⟩
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  decide +kernel
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 18670875207
noncomputable def c72t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30fcc33f0cfc3f00c8c3df0f40010003c00300403e
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c72t⟩
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  decide +kernel
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 21230875207
noncomputable def c73tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3007fc00007cc00003c00fc003c0
noncomputable def c73tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc333ccc0323c04c3d3cf403e
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c73t⟩
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tl.values = true := by
  decide +kernel
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tr.values = true := by
  decide +kernel
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 23790875207
noncomputable def c74t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc03e00c83f230ccc3d33f40010003c003004ffd
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c74t⟩
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  decide +kernel
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 1070755247
noncomputable def c75tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd30043013c040cc00000c00f00001
noncomputable def c75tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3303ccc3300c803e00cc333
noncomputable def c75t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c75tl c75tr
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c75t⟩
theorem c75tl_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tl.values = true := by
  decide +kernel
theorem c75tr_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tr.values = true := by
  decide +kernel
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c75tl c75tr (by decide +kernel) c75tl_closed c75tr_closed
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 1070755447
noncomputable def c76tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0d0c34c010c04f013f000fc0000cc00f00001
noncomputable def c76tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f330cf33300c803ec0ccf33
noncomputable def c76t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c76tl c76tr
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c76t⟩
theorem c76tl_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tl.values = true := by
  decide +kernel
theorem c76tr_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tr.values = true := by
  decide +kernel
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c76tl c76tr (by decide +kernel) c76tl_closed c76tr_closed
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 1070739567
noncomputable def c77tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc334f0cdcc004c00df00340001c0004c0fc0000000fcf03f03001
noncomputable def c77tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cf3033000f8c03ef00f833f23cfcbc032000c8c03200fcbf3f2
noncomputable def c77t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c77tl c77tr
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c77t⟩
theorem c77tl_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tl.values = true := by
  decide +kernel
theorem c77tr_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tr.values = true := by
  decide +kernel
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 2) c77t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c77tl c77tr (by decide +kernel) c77tl_closed c77tr_closed
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 1070747567
noncomputable def c78tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cd0c00430cd3c337c0fc0000000fc303f00001
noncomputable def c78tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33033300fbc03e0c0cff3f200fc833f23cfc8003e
noncomputable def c78t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c78tl c78tr
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c78t⟩
theorem c78tl_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tl.values = true := by
  decide +kernel
theorem c78tr_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tr.values = true := by
  decide +kernel
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 2) c78t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c78tl c78tr (by decide +kernel) c78tl_closed c78tr_closed
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 59531207
noncomputable def c79t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf803203c8c0100030000004c0d
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c79t⟩
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  decide +kernel
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 1403555207
noncomputable def c80tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc334f0010c034c001000030000000043001
noncomputable def c80tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3003c00fe3000c003e0c0c800f200fc8303e
noncomputable def c80t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c80tl c80tr
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c80t⟩
theorem c80tl_closed : every (GhostNGram.checkLocal c80M c80S 2) c80tl.values = true := by
  decide +kernel
theorem c80tr_closed : every (GhostNGram.checkLocal c80M c80S 2) c80tr.values = true := by
  decide +kernel
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 2) c80t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c80tl c80tr (by decide +kernel) c80tl_closed c80tr_closed
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 2683555207
noncomputable def c81tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf334c0df0340cd3007c010000001c00400d
noncomputable def c81tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf20fc80f2c3c8cf2c0c8c323f37fcd00cbc32
noncomputable def c81tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c81tll c81tlr
noncomputable def c81trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe0ff80fec3f8cfec0f8c3e3fcbff200fbc3e
noncomputable def c81trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cfc00c00f3ffbffe000f00f
noncomputable def c81tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c81trl c81trr
noncomputable def c81t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c81tl c81tr
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c81t⟩
theorem c81tll_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tll.values = true := by
  decide +kernel
theorem c81tlr_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tlr.values = true := by
  decide +kernel
theorem c81tl_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c81tll c81tlr (by decide +kernel) c81tll_closed c81tlr_closed
theorem c81trl_closed : every (GhostNGram.checkLocal c81M c81S 1) c81trl.values = true := by
  decide +kernel
theorem c81trr_closed : every (GhostNGram.checkLocal c81M c81S 1) c81trr.values = true := by
  decide +kernel
theorem c81tr_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c81trl c81trr (by decide +kernel) c81trl_closed c81trr_closed
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c81tl c81tr (by decide +kernel) c81tl_closed c81tr_closed
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 3963555207
noncomputable def c82tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd3037c0d3334c010000001c007c01
noncomputable def c82tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf203cb0f233c8c32ff34032c0cbc32
noncomputable def c82tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c82tll c82tlr
noncomputable def c82trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fe30fbc3e03f803ecfc8ff2ffcb03e
noncomputable def c82trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc00f00fc33cffef3f83fecffbffe
noncomputable def c82tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c82trl c82trr
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c82t⟩
theorem c82tll_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tll.values = true := by
  decide +kernel
theorem c82tlr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tlr.values = true := by
  decide +kernel
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c82tll c82tlr (by decide +kernel) c82tll_closed c82tlr_closed
theorem c82trl_closed : every (GhostNGram.checkLocal c82M c82S 1) c82trl.values = true := by
  decide +kernel
theorem c82trr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82trr.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c82trl c82trr (by decide +kernel) c82trl_closed c82trr_closed
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 5243555207
noncomputable def c83tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f37c0d3337ccd3007c010000001c004c0d
noncomputable def c83tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8cf2f3c83f2f0c80f200cb03230cb0f2
noncomputable def c83tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c83tll c83tlr
noncomputable def c83trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffb0fe33fbcfe30fbc3effc803ec0f80fe
noncomputable def c83trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cfc00c00f3ffbffe000f00f
noncomputable def c83tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c83trl c83trr
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c83t⟩
theorem c83tll_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tll.values = true := by
  decide +kernel
theorem c83tlr_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tlr.values = true := by
  decide +kernel
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c83tll c83tlr (by decide +kernel) c83tll_closed c83tlr_closed
theorem c83trl_closed : every (GhostNGram.checkLocal c83M c83S 1) c83trl.values = true := by
  decide +kernel
theorem c83trr_closed : every (GhostNGram.checkLocal c83M c83S 1) c83trr.values = true := by
  decide +kernel
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c83trl c83trr (by decide +kernel) c83trl_closed c83trr_closed
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 7803555207
noncomputable def c84tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc334f00100034300d00004c0010000300000c0003001
noncomputable def c84tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00f003f800033000c003e0c0c800f200fc8303e
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c84t⟩
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tl.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tr.values = true := by
  decide +kernel
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 2) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 9083555207
noncomputable def c85tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc334f0010c034c001000030000000043001
noncomputable def c85tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3003c00fe3000c003e0c0c800f200fc8303e
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c85t⟩
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tl.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tr.values = true := by
  decide +kernel
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 2) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 10363555207
noncomputable def c86tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc334f0010c034c001000030000000043001
noncomputable def c86tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3003c00fe3000c003e0c0c800f200fc8303e
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c86t⟩
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tl.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tr.values = true := by
  decide +kernel
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 2) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 11643555207
noncomputable def c87tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd0c004f0010c034000100003000030000c001
noncomputable def c87tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00f003f8c0030c00c003e0c0c800f200fc8303e
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c87t⟩
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tl.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tr.values = true := by
  decide +kernel
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 2) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 15483555207
noncomputable def c88tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd3037c0d3334c010000001c007c01
noncomputable def c88tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf203cb0f233c8c32ff34032c0cbc32
noncomputable def c88tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c88tll c88tlr
noncomputable def c88trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fe30fbc3e03f803ecfc8ff2ffcb03e
noncomputable def c88trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc00f03fc3fcffef3f83fecffbffe
noncomputable def c88tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c88trl c88trr
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c88t⟩
theorem c88tll_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tll.values = true := by
  decide +kernel
theorem c88tlr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tlr.values = true := by
  decide +kernel
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c88tll c88tlr (by decide +kernel) c88tll_closed c88tlr_closed
theorem c88trl_closed : every (GhostNGram.checkLocal c88M c88S 1) c88trl.values = true := by
  decide +kernel
theorem c88trr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88trr.values = true := by
  decide +kernel
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c88trl c88trr (by decide +kernel) c88trl_closed c88trr_closed
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 16763555207
noncomputable def c89tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd3037c0d3334c010000001c007c01
noncomputable def c89tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf203cb0f233c8c32ff34032c0cbc32
noncomputable def c89tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c89tll c89tlr
noncomputable def c89trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fe30fbc3e03f803ecfc8ff2ffcb03e
noncomputable def c89trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc00f03fc3fcffef3f83fecffbffe
noncomputable def c89tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c89trl c89trr
noncomputable def c89t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c89tl c89tr
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c89t⟩
theorem c89tll_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tll.values = true := by
  decide +kernel
theorem c89tlr_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tlr.values = true := by
  decide +kernel
theorem c89tl_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c89tll c89tlr (by decide +kernel) c89tll_closed c89tlr_closed
theorem c89trl_closed : every (GhostNGram.checkLocal c89M c89S 1) c89trl.values = true := by
  decide +kernel
theorem c89trr_closed : every (GhostNGram.checkLocal c89M c89S 1) c89trr.values = true := by
  decide +kernel
theorem c89tr_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c89trl c89trr (by decide +kernel) c89trl_closed c89trr_closed
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c89tl c89tr (by decide +kernel) c89tl_closed c89tr_closed
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 18043555207
noncomputable def c90tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f37fcdf034ccdf334c01f0040010003000c004c0d
noncomputable def c90tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2ffcbcf20fcb3f203cb0f2c0c8c32f0c8cf2
noncomputable def c90tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c90tll c90tlr
noncomputable def c90trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffefffbcfe0ffb3fe03fb0fec0f8c3ef0f8cfe
noncomputable def c90trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3ff3ff30ffc3f300fc03c0ff0ff
noncomputable def c90tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c90trl c90trr
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c90t⟩
theorem c90tll_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tll.values = true := by
  decide +kernel
theorem c90tlr_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tlr.values = true := by
  decide +kernel
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c90tll c90tlr (by decide +kernel) c90tll_closed c90tlr_closed
theorem c90trl_closed : every (GhostNGram.checkLocal c90M c90S 1) c90trl.values = true := by
  decide +kernel
theorem c90trr_closed : every (GhostNGram.checkLocal c90M c90S 1) c90trr.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c90trl c90trr (by decide +kernel) c90trl_closed c90trr_closed
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 23163555207
noncomputable def c91tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd3037c0d3334c010000001c007c01
noncomputable def c91tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf203cb0f233c8c32ff34032c0cbc32
noncomputable def c91tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c91tll c91tlr
noncomputable def c91trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fe30fbc3e03f803ecfc8ff2ffcb03e
noncomputable def c91trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc00f03fc3fcffef3f83fecffbffe
noncomputable def c91tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c91trl c91trr
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c91t⟩
theorem c91tll_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tll.values = true := by
  decide +kernel
theorem c91tlr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tlr.values = true := by
  decide +kernel
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c91tll c91tlr (by decide +kernel) c91tll_closed c91tlr_closed
theorem c91trl_closed : every (GhostNGram.checkLocal c91M c91S 1) c91trl.values = true := by
  decide +kernel
theorem c91trr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91trr.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c91trl c91trr (by decide +kernel) c91trl_closed c91trr_closed
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 187555207
noncomputable def c92tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c8f00dfc03400320c0073001000000001c0004300d
noncomputable def c92tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c003300fbc03e3000ff0f2003c830f23c3c8003e
noncomputable def c92t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c92tl c92tr
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c92t⟩
theorem c92tl_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tl.values = true := by
  decide +kernel
theorem c92tr_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tr.values = true := by
  decide +kernel
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 2) c92t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c92tl c92tr (by decide +kernel) c92tl_closed c92tr_closed
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 251555207
noncomputable def c93tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc032f00c800323c037f00dc00cb30010c03700010000000010c007300d
noncomputable def c93tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc003f000cc03e000fb003ef00fb30f23c3cbc0f2c03c8c0f20c3cbf0f2
noncomputable def c93t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c93tl c93tr
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c93t⟩
theorem c93tl_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tl.values = true := by
  decide +kernel
theorem c93tr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tr.values = true := by
  decide +kernel
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 2) c93t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c93tl c93tr (by decide +kernel) c93tl_closed c93tr_closed
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 443555207
noncomputable def c94t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c00c03203c803e300400d0000c000004c0d
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c94t⟩
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  decide +kernel
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 507555207
noncomputable def c95t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c0f200f8c0d00000013004032
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c95t⟩
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  decide +kernel
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 1851555207
noncomputable def c96tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc334f0010c034c001000030000000043001
noncomputable def c96tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3003c00fe3000c003e0c0c800f200fc8303e
noncomputable def c96t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c96tl c96tr
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c96t⟩
theorem c96tl_closed : every (GhostNGram.checkLocal c96M c96S 2) c96tl.values = true := by
  decide +kernel
theorem c96tr_closed : every (GhostNGram.checkLocal c96M c96S 2) c96tr.values = true := by
  decide +kernel
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 2) c96t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c96tl c96tr (by decide +kernel) c96tl_closed c96tr_closed
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 1915555207
noncomputable def c97t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03ec00cc033034032000000130040f2
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c97t⟩
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  decide +kernel
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 8315555207
noncomputable def c98t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03ec00cc033034032000000130040f2
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c98t⟩
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  decide +kernel
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 21115555207
noncomputable def c99tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c34f013034c0100000c00004301
noncomputable def c99tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf03c30cc0303c803ec00f303
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c99t⟩
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tl.values = true := by
  decide +kernel
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tr.values = true := by
  decide +kernel
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 827555207
noncomputable def c100tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc8f00dfc03730010000000010c004300d
noncomputable def c100tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00cfc03e300cc003e0c3c8f0f2fc3c8c03e
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c100t⟩
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tl.values = true := by
  decide +kernel
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tr.values = true := by
  decide +kernel
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 2) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 14971555207
noncomputable def c101tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00dfc034300d30037c00dcc0343001cc0040001000033000c0004f001
noncomputable def c101tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0f2f03c800f20c0cb3032c03cb0032300cbf0cdcc334f0cd000cbc032
noncomputable def c101tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c101tll c101tlr
noncomputable def c101trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ec00f8f3f20cfcb33f2fcfcb03f230fcbf0f2cc3c8f0f200fcbc3f2
noncomputable def c101trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300ffc03fc00ccc033f00cf00fe303fb303ef00f8303e003fbc0fe
noncomputable def c101tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c101trl c101trr
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c101t⟩
theorem c101tll_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tll.values = true := by
  decide +kernel
theorem c101tlr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tlr.values = true := by
  decide +kernel
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c101tll c101tlr (by decide +kernel) c101tll_closed c101tlr_closed
theorem c101trl_closed : every (GhostNGram.checkLocal c101M c101S 2) c101trl.values = true := by
  decide +kernel
theorem c101trr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101trr.values = true := by
  decide +kernel
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c101trl c101trr (by decide +kernel) c101trl_closed c101trr_closed
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 2) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 1083555207
noncomputable def c102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc343013c04c0d3f000010000cc00f00c01
noncomputable def c102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f303cf0f30fcf03300c80f200fb333
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c102t⟩
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tl.values = true := by
  decide +kernel
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tr.values = true := by
  decide +kernel
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 1147555207
noncomputable def c103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf333c3cc33e03c803ec0ccf0d3f04c0d3c040000004c013304032
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c103t⟩
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  decide +kernel
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 8955555207
noncomputable def c104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8c0d3c34c0100003000004f01
noncomputable def c104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f3f33fcf0f300fb033cccccf3
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c104t⟩
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tl.values = true := by
  decide +kernel
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tr.values = true := by
  decide +kernel
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 21755555207
noncomputable def c105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x323c04c0d3c34c0100003c00004301
noncomputable def c105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff3f33fcf0f300fb033cccccf3
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c105t⟩
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tl.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tr.values = true := by
  decide +kernel
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 891571387
noncomputable def c106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0d3c34f01fc07cc10004c01000000c0c33c01
noncomputable def c106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc3e3cf80fe03c83f200c8c323cc803e
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c106t⟩
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tl.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tr.values = true := by
  decide +kernel
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 123571487
noncomputable def c107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c03203c803e0004c01000300000f0c0d
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c107t⟩
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  decide +kernel
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 763571487
noncomputable def c108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc03203c803e0004c010003c0000f0c0d
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c108t⟩
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  decide +kernel
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 18043595207
noncomputable def c109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0f200f8c033004c0d00030000004032
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c109t⟩
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  decide +kernel
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 1403635207
noncomputable def c110t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf00f003f8f003000f800f200fc8303e0c3f4f0010c0f4000100003c0000c0040032
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c110t⟩
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 2) c110t.values = true := by
  decide +kernel
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 2683635207
noncomputable def c111tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd33f703d30f7c3dc004c0100030000007c01
noncomputable def c111tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3cbc3203cb0f200cb032cff4ffdfff4c32
noncomputable def c111tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c111tll c111tlr
noncomputable def c111trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef3fbc3e03fb0fe00fb03ecfc8ff2ffc8c3e
noncomputable def c111trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fc0f333fccf300fc03cff8ffefff8c0f
noncomputable def c111tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c111trl c111trr
noncomputable def c111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c111tl c111tr
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c111t⟩
theorem c111tll_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tll.values = true := by
  decide +kernel
theorem c111tlr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tlr.values = true := by
  decide +kernel
theorem c111tl_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c111tll c111tlr (by decide +kernel) c111tll_closed c111tlr_closed
theorem c111trl_closed : every (GhostNGram.checkLocal c111M c111S 1) c111trl.values = true := by
  decide +kernel
theorem c111trr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111trr.values = true := by
  decide +kernel
theorem c111tr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c111trl c111trr (by decide +kernel) c111trl_closed c111trr_closed
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c111tl c111tr (by decide +kernel) c111tl_closed c111tr_closed
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 3963635207
noncomputable def c112tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f4c3df0f4cfdc004c0100030000007c01
noncomputable def c112tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf203cb0f233c8c32fff4032c0cbc32
noncomputable def c112tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c112tll c112tlr
noncomputable def c112trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fe30fbc3e03f803ecfc8ff2ffcb03e
noncomputable def c112trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff00fc0ff33cffef3f83fecffbffe
noncomputable def c112tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c112trl c112trr
noncomputable def c112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c112tl c112tr
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c112t⟩
theorem c112tll_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tll.values = true := by
  decide +kernel
theorem c112tlr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tlr.values = true := by
  decide +kernel
theorem c112tl_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c112tll c112tlr (by decide +kernel) c112tll_closed c112tlr_closed
theorem c112trl_closed : every (GhostNGram.checkLocal c112M c112S 1) c112trl.values = true := by
  decide +kernel
theorem c112trr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112trr.values = true := by
  decide +kernel
theorem c112tr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c112trl c112trr (by decide +kernel) c112trl_closed c112trr_closed
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c112tl c112tr (by decide +kernel) c112tl_closed c112tr_closed
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 5243635207
noncomputable def c113tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffdf0f4cfdf3f4c01f0040010003000c004c3d
noncomputable def c113tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2ffcbcf20fcb3f203cb0f2c0c8c32f0c8cf2
noncomputable def c113tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c113tll c113tlr
noncomputable def c113trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffefffbcfe0ffb3fe03fb0fec0f8c3ef0f8cfe
noncomputable def c113trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cfff3f0cff33c3cfc03fc0fc00fc03003c0cf
noncomputable def c113tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c113trl c113trr
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c113t⟩
theorem c113tll_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tll.values = true := by
  decide +kernel
theorem c113tlr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tlr.values = true := by
  decide +kernel
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c113tll c113tlr (by decide +kernel) c113tll_closed c113tlr_closed
theorem c113trl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113trl.values = true := by
  decide +kernel
theorem c113trr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113trr.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c113trl c113trr (by decide +kernel) c113trl_closed c113trr_closed
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 9083635207
noncomputable def c114t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf00f003f8f003000f800f200fc8303e0c3f4f0010c0f4000100003c0000c0040032
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c114t⟩
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 2) c114t.values = true := by
  decide +kernel
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 10363635207
noncomputable def c115t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf00f003f8f003000f800f200fc8303e0c3f4f0010c0f4000100003c0000c0040032
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c115t⟩
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 2) c115t.values = true := by
  decide +kernel
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 11643635207
noncomputable def c116tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf20c0f430fd000c8300100003c00000004f001
noncomputable def c116tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c03c000f0c03c0003000f8303e003f8f003
noncomputable def c116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c116tl c116tr
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c116t⟩
theorem c116tl_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tl.values = true := by
  decide +kernel
theorem c116tr_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tr.values = true := by
  decide +kernel
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 2) c116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c116tl c116tr (by decide +kernel) c116tl_closed c116tr_closed
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 15483635207
noncomputable def c117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3203c8ffd33f7cfdfff7c0130f400100030003007c3d
noncomputable def c117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc033ffbffef0fccfef3fbc3e00f8c3e03f83fe
noncomputable def c117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c117tl c117tr
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c117t⟩
theorem c117tl_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tl.values = true := by
  decide +kernel
theorem c117tr_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tr.values = true := by
  decide +kernel
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c117tl c117tr (by decide +kernel) c117tl_closed c117tr_closed
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 16763635207
noncomputable def c118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c83f23ff4032f0cbc0130f400100030003004cfd
noncomputable def c118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3ffffffffbc03f0ffcfe0ff80fe30fbc3e33f8ffe
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c118t⟩
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tl.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tr.values = true := by
  decide +kernel
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 18043635207
noncomputable def c119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc803e3ff403203cbc0130f400100030003004cfd
noncomputable def c119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffffef00fc3ff3f83fef0f80fe33f8ffe
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c119t⟩
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tl.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tr.values = true := by
  decide +kernel
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 21883635207
noncomputable def c120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf20fcbffdf3f4ffd00cbc0130f400100030003004cfd
noncomputable def c120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3ffffffffbc03f0ffcfe0ff80fe30fbc3e33f8ffe
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c120t⟩
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tl.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tr.values = true := by
  decide +kernel
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 23163635207
noncomputable def c121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc803e3ff403203cbc0130f400100030003004cfd
noncomputable def c121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffffef00fc3ff3f83fef0f80fe33f8ffe
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c121t⟩
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tl.values = true := by
  decide +kernel
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tr.values = true := by
  decide +kernel
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 251635207
noncomputable def c122t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f003f00f8f003fc3c800f23c3c8003e000c8303dfc0f43001000000001cc007c032
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 5 3 2 0x3f3c3f00), c122t⟩
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 2) c122t.values = true := by
  decide +kernel
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 443635227
noncomputable def c123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c03203c803e0004c0100030003030c3d
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c123t⟩
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  decide +kernel
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 443635267
noncomputable def c124tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03d000cb30010c0f4f03dfc030000100000300c3c0303001
noncomputable def c124tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc00cc03ef00f8f0033c3cbf0f2f00c800f20c3c8003e
noncomputable def c124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c124tl c124tr
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c124t⟩
theorem c124tl_closed : every (GhostNGram.checkLocal c124M c124S 2) c124tl.values = true := by
  decide +kernel
theorem c124tr_closed : every (GhostNGram.checkLocal c124M c124S 2) c124tr.values = true := by
  decide +kernel
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 2) c124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c124tl c124tr (by decide +kernel) c124tl_closed c124tr_closed
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 443635287
noncomputable def c125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03c00cc0300f803203c800300f4001300400c0000c003030c3d
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c125t⟩
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  decide +kernel
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 443635327
noncomputable def c126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c03203c803e0004c01000000c3030c3d
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c126t⟩
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  decide +kernel
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 443635347
noncomputable def c127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300fc0300c80f200f8c0100f4c0c000000c0004c3d
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c127t⟩
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  decide +kernel
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 443635367
noncomputable def c128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0300c80f200f8c010000c0c0004c3d
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c128t⟩
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  decide +kernel
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 443635527
noncomputable def c129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf010004c010c04f3c00003c030f00fc
noncomputable def c129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0ff03f30c03e3cf403203cbc03
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c129t⟩
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tl.values = true := by
  decide +kernel
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tr.values = true := by
  decide +kernel
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 1851635207
noncomputable def c130t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf00f003f8f003000f800f200fc8303e0c3f4f0010c0f4000100003c0000c0040032
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c130t⟩
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 2) c130t.values = true := by
  decide +kernel
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 1915635207
noncomputable def c131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f200fbc033004c3d00030000004032
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c131t⟩
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  decide +kernel
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 1083635327
noncomputable def c132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3cc03e00c80f2f0ccc3d3004f013f300000c30ccc0004f3d
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c132t⟩
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  decide +kernel
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 1083635347
noncomputable def c133tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf43013c04c3d3f300010000ccc0f30c01
noncomputable def c133tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcfc3300c80f200fbf33
noncomputable def c133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c133tl c133tr
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c133t⟩
theorem c133tl_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tl.values = true := by
  decide +kernel
theorem c133tr_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tr.values = true := by
  decide +kernel
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c133tl c133tr (by decide +kernel) c133tl_closed c133tr_closed
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 1083635367
noncomputable def c134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3cc33e03c803ef0ccf3d3c04c3d00040003330fcc3004032
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c134t⟩
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  decide +kernel
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 1083635527
noncomputable def c135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf010004c010c043fc00003c033f0ffc
noncomputable def c135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cc03e3cf403203cbc33
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c135t⟩
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tl.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tr.values = true := by
  decide +kernel
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 2427635207
noncomputable def c136t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf00f003f8f033000f800f200fc8303e0c3f4f0010c0f4000100003c0000c0040032
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c136t⟩
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 2) c136t.values = true := by
  decide +kernel
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 14139651287
noncomputable def c137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x301033000130040c00000c003c00cc0
noncomputable def c137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f03c803e00fcf3d00f4c3d0cf4032
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c137t⟩
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tl.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tr.values = true := by
  decide +kernel
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 1339651487
noncomputable def c138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03203c803e0004c01000300003f0c3d
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c138t⟩
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  decide +kernel
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 14139651487
noncomputable def c139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03203c803e0004c010003c0003f0c3d
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c139t⟩
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  decide +kernel
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 14139675427
noncomputable def c140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc03203c803e0004c010003c0030f0c3d
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c140t⟩
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  decide +kernel
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 18043675207
noncomputable def c141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc3e0fc803203c803e33f7c0130f400100030003004ffd
noncomputable def c141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30ffffef00c3fe33fbcfe3ffbc3f
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c141t⟩
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tl.values = true := by
  decide +kernel
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tr.values = true := by
  decide +kernel
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 18683675207
noncomputable def c142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30fc03ef0cfc3f00c8c3df0f40010003c0030040f2
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c142t⟩
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  decide +kernel
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 126835427
noncomputable def c143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030c03d00c803e00f000100030003000c01
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c143t⟩
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  decide +kernel
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 126851427
noncomputable def c144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c03200f803d0c04f010cf400100f033c03000003000f003300c01
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c144t⟩
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  decide +kernel
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 126859427
noncomputable def c145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf010cf00013004cc00000c003c0003c
noncomputable def c145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c03e0cf8032330403d0cf4332
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c145t⟩
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tl.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tr.values = true := by
  decide +kernel
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 126867427
noncomputable def c146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c0fe030c0f230f403200f8c0103f000100f00003003c0030f003d
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c146t⟩
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  decide +kernel
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 7806723467
noncomputable def c147tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc04f0c1030043c013f00400010c004003c000000300030f0f001
noncomputable def c147tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf0333c3c3e0ccf800c30ccc8003e000c830320f0c8303e
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64705) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c147t⟩
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tl.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tr.values = true := by
  decide +kernel
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 2) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64705) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 9086723467
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0c13f30433013f00403013cc0430013c0040c3c00000003c000043c01
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c0ccf0f0f8333e0030c003e0c0f83c320c0c80c320ccc80c3e
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 2) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 2) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 2) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 11646723467
noncomputable def c149tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc04f0c100c043c013f00433010c0040c3c000040cc00000000c0000f0f001
noncomputable def c149tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33c0ccf00c0c3c3e0ccf800c30c0f83332000f80c32000c830320f0c80c3e
noncomputable def c149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64705) c149tl c149tr
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c149t⟩
theorem c149tl_closed : every (GhostNGram.checkLocal c149M c149S 2) c149tl.values = true := by
  decide +kernel
theorem c149tr_closed : every (GhostNGram.checkLocal c149M c149S 2) c149tr.values = true := by
  decide +kernel
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 2) c149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64705) c149tl c149tr (by decide +kernel) c149tl_closed c149tr_closed
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 20606723467
noncomputable def c150tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff013cf040f010f004fc010fc0400010c004003c0000003c0030f0f001
noncomputable def c150tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc0cff0f0f83f3e0030c003e0c0f83c320c0c80c320fcc80c3e
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 2 3 2 0xc0), c150t⟩
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tl.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tr.values = true := by
  decide +kernel
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 2) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 24446723467
noncomputable def c151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c303fcc3e30c803e030cc01f0040fc000003c0004032
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c151t⟩
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  decide +kernel
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 126723487
noncomputable def c152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc300c803e300c001000300000f0c01
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c152t⟩
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  decide +kernel
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 126731567
noncomputable def c153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c03203c803e0004c01000300000f0c0d
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c153t⟩
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  decide +kernel
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 126747567
noncomputable def c154tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc8c0320c034f00dfc03400010c004c03c00000003cf00f33001
noncomputable def c154tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0c3fc30fc03e0030c30c3fc3c8003e003c830f23c3c8c03e
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c154t⟩
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tl.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tr.values = true := by
  decide +kernel
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 2) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 7870827207
noncomputable def c155tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f304003d3f004f3013c304f0010300400010000003000c0043c01
noncomputable def c155tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf0333c3c3e0ccf800c30ccc8003e000c830320f0c8303e
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3133) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c155t⟩
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tl.values = true := by
  decide +kernel
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tr.values = true := by
  decide +kernel
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 2) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3133) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 20670827207
noncomputable def c156tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3d030f4ff0103c043f013cf04f0010f00400010000003c00c004fc01
noncomputable def c156tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc0cff0f0f83f3e0030c003e0c0f83c320c0c80c320fcc80c3e
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 2 3 2 0xc0), c156t⟩
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tl.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tr.values = true := by
  decide +kernel
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 2) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 7870835207
noncomputable def c157tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf403dc0f70c13c07f01f307c01c004c013c000000c033000007301
noncomputable def c157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf330c0cf030cc033c0f0c330f803ec0f8c3200cb0323cc8f3e
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c157t⟩
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tl.values = true := by
  decide +kernel
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tr.values = true := by
  decide +kernel
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 20670835207
noncomputable def c158tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf4c3c13cf043f0103c04cf013fc043c013c004cc0130004000000f0000010c004fc01
noncomputable def c158tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fc00c3003fc3c030fcf830030fc0c0c3e000f8303e0f0c800320c0c80c320fcc83c3e
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3133) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 2 3 2 0xc0), c158t⟩
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tl.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tr.values = true := by
  decide +kernel
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 2) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3133) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 14398851207
noncomputable def c159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc0c300fc03200f433d00f83010004c0103000003000f003300f01
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c159t⟩
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  decide +kernel
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 14398859207
noncomputable def c160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc13004f010304cc00000c003c00001
noncomputable def c160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0c300fc03e0cf40320cc833e
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c160t⟩
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tl.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tr.values = true := by
  decide +kernel
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 23358731207
noncomputable def c161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0f200f80c33004c0d00030000004032
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c161t⟩
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  decide +kernel
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 766723227
noncomputable def c162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03200f800100030003030c01
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c162t⟩
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  decide +kernel
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 8446723247
noncomputable def c163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c04c01f0073013c3000100003003033001
noncomputable def c163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc3e3cf80f330c8f32c307cc100c803e
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c163t⟩
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tl.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tr.values = true := by
  decide +kernel
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 9726723247
noncomputable def c164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c07c010c0730100070010000c0c3c30c01
noncomputable def c164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc3e3cf80f330c8f32c307cc100c803e
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c164t⟩
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tl.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tr.values = true := by
  decide +kernel
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 11006723247
noncomputable def c165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f01c307c01cc04f0100070010000c0c3c30c01
noncomputable def c165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3033cc3e0cf8f3e0cc8f32f30403230c803e
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c165t⟩
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tl.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tr.values = true := by
  decide +kernel
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 21246723247
noncomputable def c166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c07f01f004301cc04001c004c0c00003c03c30c01
noncomputable def c166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303fc03e30f8f3e00c8c32f3073c1ff04f32
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c166t⟩
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tl.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tr.values = true := by
  decide +kernel
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 22526723247
noncomputable def c167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc1f307f01cc04f01c3070013004f0c0000c0c0007c01
noncomputable def c167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303fc33e00f8c3e3cf8c320ccbfc1cf04fc100c8f32
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c167t⟩
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tl.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tr.values = true := by
  decide +kernel
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 766723267
noncomputable def c168tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc83001cc007f00c00000300c3c0300001
noncomputable def c168tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cc30f33c3cfc03ef00c8003e300f800f3
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c168t⟩
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tl.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tr.values = true := by
  decide +kernel
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 2) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 766739287
noncomputable def c169tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00df003700010c00730013c033f00c0000330000c0300001
noncomputable def c169tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f3fc3cfc033003cc30f3300fbc03e300cbc032000f8c033
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c169t⟩
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tl.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tr.values = true := by
  decide +kernel
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 2) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 766747287
noncomputable def c170tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc032000cb0032300343001cc007c00d00004f00cfc030300c000033000cc0330001
noncomputable def c170tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3cff0f30c3ccc0f3f03cf30f3003ccc033f00ccc03e000fb003ef00fb00f3
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c170t⟩
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tl.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tr.values = true := by
  decide +kernel
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 2) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 766771287
noncomputable def c171t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300cc00f3300340032000f800010c00730000000030000c030000d
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c171t⟩
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 2) c171t.values = true := by
  decide +kernel
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 766779287
noncomputable def c172t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc0032000f8c0330000430010000330000c030c00d
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c172t⟩
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 2) c172t.values = true := by
  decide +kernel
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 766819287
noncomputable def c173tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00f43001cc004c03d3c033f00c0000330000c0300001
noncomputable def c173tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f3003cc30f33c3ccc033000f8c03ef00fbc033
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c173t⟩
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tl.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tr.values = true := by
  decide +kernel
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 2) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 766851287
noncomputable def c174tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0043c010f0333cc00c03000010330030c0cc3033c00000033000ccc003cc0
noncomputable def c174tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc333003ccc033000f80c3e330ccc33d000c8cc3d0cc04c03d00cf40c32
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 769) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c174t⟩
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tl.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tr.values = true := by
  decide +kernel
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 2) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 769) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part030
