import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part083
noncomputable def c0M : Machine 4 := unpackMachine4 67071247
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c300c80f2030c031000000c033000d
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 67079247
noncomputable def c1t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c303c800300c4000033000d
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1t⟩
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  decide +kernel
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 67135247
noncomputable def c2t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c300f40f203300003000031
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2t⟩
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  decide +kernel
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 70343247
noncomputable def c3t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c300f40f20338031000000c0330c31
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3t⟩
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  decide +kernel
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 76743247
noncomputable def c4t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c3c303c800e0338c3100f40cc000000c00c4032
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c4t⟩
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  decide +kernel
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 86343247
noncomputable def c5tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc430f1030c43c310ccc40ccc000c40f00000000300003303031
noncomputable def c5tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3803c3003380cce00f38033d03cf4003d0cfc43ff1030f400f2
noncomputable def c5t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c5tl c5tr
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c5t⟩
theorem c5tl_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tl.values = true := by
  decide +kernel
theorem c5tr_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tr.values = true := by
  decide +kernel
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 2) c5t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c5tl c5tr (by decide +kernel) c5tl_closed c5tr_closed
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 89543247
noncomputable def c6tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f403d30f4ff133c7cf1ffc4f31f0c433100c400003303cc30c7f31
noncomputable def c6tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfceff3bcce0338cce0f3bffd0ff4ffd33f4f3dfcf40fdf3f40f2
noncomputable def c6t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c6tl c6tr
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c6t⟩
theorem c6tl_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tl.values = true := by
  decide +kernel
theorem c6tr_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tr.values = true := by
  decide +kernel
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c6tl c6tr (by decide +kernel) c6tl_closed c6tr_closed
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 92743247
noncomputable def c7tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf31fcc4c31f0c433103303cc000000c0c30031
noncomputable def c7tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3dfcf4c3df0f433d3fc7ff133c7cf10fc403d
noncomputable def c7tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c7tll c7tlr
noncomputable def c7trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe303833203c83f23ff7ffd33f7cfd0ff4032
noncomputable def c7trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc30f0c3ce3f3bfce0338cce0c38f0efc3bcce
noncomputable def c7tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c7trl c7trr
noncomputable def c7t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c7tl c7tr
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c7t⟩
theorem c7tll_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tll.values = true := by
  decide +kernel
theorem c7tlr_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tlr.values = true := by
  decide +kernel
theorem c7tl_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c7tll c7tlr (by decide +kernel) c7tll_closed c7tlr_closed
theorem c7trl_closed : every (GhostNGram.checkLocal c7M c7S 1) c7trl.values = true := by
  decide +kernel
theorem c7trr_closed : every (GhostNGram.checkLocal c7M c7S 1) c7trr.values = true := by
  decide +kernel
theorem c7tr_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c7trl c7trr (by decide +kernel) c7trl_closed c7trr_closed
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c7tl c7tr (by decide +kernel) c7tl_closed c7tr_closed
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 95943247
noncomputable def c8tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f10f3c40331000c4303103cc40fc0003300cc00000000c000f000ccc
noncomputable def c8tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c03c300f380fce00c0c00f2033c8033d0ffc4003d03cf400ce
noncomputable def c8t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c8tl c8tr
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c8t⟩
theorem c8tl_closed : every (GhostNGram.checkLocal c8M c8S 2) c8tl.values = true := by
  decide +kernel
theorem c8tr_closed : every (GhostNGram.checkLocal c8M c8S 2) c8tr.values = true := by
  decide +kernel
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 2) c8t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c8tl c8tr (by decide +kernel) c8tl_closed c8tr_closed
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 118343247
noncomputable def c9tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc400310c0c400cc0000003c003f000ccc
noncomputable def c9tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0c00fe03ff800f20ffc4003d03cf40cf2
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 1 3 2 0x0), c9t⟩
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tl.values = true := by
  decide +kernel
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tr.values = true := by
  decide +kernel
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 2) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 121543247
noncomputable def c10tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d03f43f100f4c3d00c4c3100000cc0f33c31
noncomputable def c10tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0fe33fbcfefff40f2f3f43fd3ff43f2
noncomputable def c10t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c10tl c10tr
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c10t⟩
theorem c10tl_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tl.values = true := by
  decide +kernel
theorem c10tr_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tr.values = true := by
  decide +kernel
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c10tl c10tr (by decide +kernel) c10tl_closed c10tr_closed
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 124743247
noncomputable def c11tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd30f7c3d03f4c31f0c43cc00000cc00c403d
noncomputable def c11tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0f0fcfe0ff8ffe0fc80fe3ff7ffd03c8cfe
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c11t⟩
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tl.values = true := by
  decide +kernel
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tr.values = true := by
  decide +kernel
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 127943247
noncomputable def c12t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f203f8c3100000cc00c403d
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c12t⟩
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  decide +kernel
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 1347151247
noncomputable def c13t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30c80f20f0c031000000c033003d
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c13t⟩
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  decide +kernel
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 2627151247
noncomputable def c14t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0f20f0c03d00000cc00c4c32
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c14t⟩
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  decide +kernel
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 5187151247
noncomputable def c15t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0030f0c00f00f4c3200000cc00c40f2
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c15t⟩
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  decide +kernel
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 7747151247
noncomputable def c16tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf43032000f40c3d00cf40ccc000c40f00000000300003300c31
noncomputable def c16tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c0fcf00f0c00cf0333c3cf20cfc800f20ccc83f320c3c83ff2
noncomputable def c16t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c16tl c16tr
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c16t⟩
theorem c16tl_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tl.values = true := by
  decide +kernel
theorem c16tr_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tr.values = true := by
  decide +kernel
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 2) c16t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c16tl c16tr (by decide +kernel) c16tl_closed c16tr_closed
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 9027151247
noncomputable def c17tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c8003d00cf40f3d000c403310000000cc033300f31
noncomputable def c17tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf00f0c00cf00f3c33f20c3c80cf20f3c83ff2
noncomputable def c17t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c17tl c17tr
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c17t⟩
theorem c17tl_closed : every (GhostNGram.checkLocal c17M c17S 2) c17tl.values = true := by
  decide +kernel
theorem c17tr_closed : every (GhostNGram.checkLocal c17M c17S 2) c17tr.values = true := by
  decide +kernel
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 2) c17t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c17tl c17tr (by decide +kernel) c17tl_closed c17tr_closed
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 11587151247
noncomputable def c18tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33d03cf40f31000c40331000f40fc0003300cc00000000c000f000ccc
noncomputable def c18tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c0fcf03c0c03c30033c33f20ffc80cf2003c830f20f3c80303
noncomputable def c18t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c18tl c18tr
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c18t⟩
theorem c18tl_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tl.values = true := by
  decide +kernel
theorem c18tr_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tr.values = true := by
  decide +kernel
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 2) c18t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c18tl c18tr (by decide +kernel) c18tl_closed c18tr_closed
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 14147151247
noncomputable def c19tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb03100f703dc330ccc0000c0c0330031
noncomputable def c19tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff3c3c3c8cf20f0cfc3
noncomputable def c19t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c19tl c19tr
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c19t⟩
theorem c19tl_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tl.values = true := by
  decide +kernel
theorem c19tr_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tr.values = true := by
  decide +kernel
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c19tl c19tr (by decide +kernel) c19tl_closed c19tr_closed
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 15427151247
noncomputable def c20t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fc3c3f0c80f203fcc3df0f403100000cc00f4c32
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c20t⟩
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  decide +kernel
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 20547151247
noncomputable def c21tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf4003103cc400cc0000003c003f000ccc
noncomputable def c21tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc03c3003fc33f20c0c800f2033c83ff2
noncomputable def c21t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c21tl c21tr
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 1 3 2 0x0), c21t⟩
theorem c21tl_closed : every (GhostNGram.checkLocal c21M c21S 2) c21tl.values = true := by
  decide +kernel
theorem c21tr_closed : every (GhostNGram.checkLocal c21M c21S 2) c21tr.values = true := by
  decide +kernel
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 2) c21t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c21tl c21tr (by decide +kernel) c21tl_closed c21tr_closed
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 24387151247
noncomputable def c22t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0f20f0c03d00000cc00c4c32
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c22t⟩
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  decide +kernel
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 70359247
noncomputable def c23t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc030f0c03d03c80ce033003100030000030c31
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c23t⟩
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  decide +kernel
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 73559247
noncomputable def c24t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0f20338c0300c4c310003000033003d
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c24t⟩
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  decide +kernel
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 76759247
noncomputable def c25t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c303380f20038c0300f403130c400c00030000330032
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c25t⟩
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  decide +kernel
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 86359247
noncomputable def c26tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x17832e851278002ba900114bc1920000000228102240009e564f50057a4093d57a5e900004004591c000000004024f500001000011065e4700040af0648
noncomputable def c26tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x11278af0533449f4bc14cc00008a74030000cb9d00d127800050b0001065ce08089005783e449f4bd2ea40895e0c7dd00000114e080895e9783e
noncomputable def c26t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1178845793193) c26tl c26tr
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x17a5e0cb8057a5e82bd29780af0bc1801140010000), (unpackWindows 4 3 5 0x224893c0040000), c26t⟩
theorem c26tl_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tl.values = true := by
  decide +kernel
theorem c26tr_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tr.values = true := by
  decide +kernel
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 2) c26t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1178845793193) c26tl c26tr (by decide +kernel) c26tl_closed c26tr_closed
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 105559247
noncomputable def c27t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cc03f00ccfe03c80fef3f8c3df0c403d00c4000c0000cc30c7c3d
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c27t⟩
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  decide +kernel
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 118359247
noncomputable def c28tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28f54597a4493d4015e9128f50057a4493d5165e910004004591c000000004024f50000100a3d40000400004459791c
noncomputable def c28tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x11278002ba900000008a040890002795000178b2e864f532f16500010cbc59224f50af1650a3d42bc59428f532f1650
noncomputable def c28tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1085216328) c28tll c28tlr
noncomputable def c28trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1eaa00578be00000114e0800045973820224015e2f80895e2c7dd449f78b2ea5547de2cba97aa80009f75eaa5e2c7dd
noncomputable def c28trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1547b2f1533449e2bc54cd5478af1533449ecbc54cd127800050b7aa9165e2f800008a74030000cb9d00d547800050b
noncomputable def c28tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 36848629950) c28trl c28trr
noncomputable def c28t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1462302157737) c28tl c28tr
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x8b2e015d9788af1bc5801140010000), (unpackWindows 8 3 5 0x7aa80449547a24fa3d527a80040000), c28t⟩
theorem c28tll_closed : every (GhostNGram.checkLocal c28M c28S 2) c28tll.values = true := by
  decide +kernel
theorem c28tlr_closed : every (GhostNGram.checkLocal c28M c28S 2) c28tlr.values = true := by
  decide +kernel
theorem c28tl_closed : every (GhostNGram.checkLocal c28M c28S 2) c28tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1085216328) c28tll c28tlr (by decide +kernel) c28tll_closed c28tlr_closed
theorem c28trl_closed : every (GhostNGram.checkLocal c28M c28S 2) c28trl.values = true := by
  decide +kernel
theorem c28trr_closed : every (GhostNGram.checkLocal c28M c28S 2) c28trr.values = true := by
  decide +kernel
theorem c28tr_closed : every (GhostNGram.checkLocal c28M c28S 2) c28tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 36848629950) c28trl c28trr (by decide +kernel) c28trl_closed c28trr_closed
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 2) c28t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1462302157737) c28tl c28tr (by decide +kernel) c28tl_closed c28tr_closed
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 127959247
noncomputable def c29t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0f203f8c0300c4c310003000033003d
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c29t⟩
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  decide +kernel
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 73447267
noncomputable def c30t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x383c300c400003300f2
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c30t⟩
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  decide +kernel
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 79847267
noncomputable def c31t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3003800300c400003300f2
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c31t⟩
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  decide +kernel
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 102255267
noncomputable def c32t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f200f80310000c00033000d
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c32t⟩
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  decide +kernel
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 102263267
noncomputable def c33t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f200f80310000c00033000d
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c33t⟩
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  decide +kernel
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 102279267
noncomputable def c34t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303c803e000c0310000c00033000d
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c34t⟩
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  decide +kernel
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 102295267
noncomputable def c35t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f200f80310000c00033000d
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c35t⟩
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  decide +kernel
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 102303267
noncomputable def c36t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f200f80310000c00033000d
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c36t⟩
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  decide +kernel
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 102311267
noncomputable def c37t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc30f0c03203c803e03300310000c00003000d
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c37t⟩
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  decide +kernel
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 102319267
noncomputable def c38t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303c803e000c0310000c00033000d
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c38t⟩
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  decide +kernel
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 102359267
noncomputable def c39tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330c00c0c030000c00000c0000c003000c
noncomputable def c39tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00cb003d000c83031303300031c00c4003d
noncomputable def c39tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196812) c39tll c39tlr
noncomputable def c39tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf0f03c330f0c30c3c030cc0c300f0c3003003fb00fe000f800f2c03c8c0f2c00f800c3
noncomputable def c39t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c39tl c39tr
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xccc00), c39t⟩
theorem c39tll_closed : every (GhostNGram.checkLocal c39M c39S 2) c39tll.values = true := by
  decide +kernel
theorem c39tlr_closed : every (GhostNGram.checkLocal c39M c39S 2) c39tlr.values = true := by
  decide +kernel
theorem c39tl_closed : every (GhostNGram.checkLocal c39M c39S 2) c39tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196812) c39tll c39tlr (by decide +kernel) c39tll_closed c39tlr_closed
theorem c39tr_closed : every (GhostNGram.checkLocal c39M c39S 2) c39tr.values = true := by
  decide +kernel
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 2) c39t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c39tl c39tr (by decide +kernel) c39tl_closed c39tr_closed
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 102375267
noncomputable def c40t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf83c303c803d0cf403e00c4cc00330f000000c000300331
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c40t⟩
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  decide +kernel
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 102383267
noncomputable def c41tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x100565f6610b00003820010acbedb00000002281022c002b3340040045b1cb4e00002cd21080000b1c0000000040116980005089c200002c71169800aa64
noncomputable def c41tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2708000785bb4e0001e16c00065fb40345a6003614e108000785bb4e80001aa808b01599be00000114e0808b00029960000acbf68800008a7403
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2683012383618) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xacab2f001401140010000), (unpackWindows 7 3 5 0x459169da709c2108400040000), c41t⟩
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 2) c41tl.values = true := by
  decide +kernel
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 2) c41tr.values = true := by
  decide +kernel
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 2) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2683012383618) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 102391267
noncomputable def c42t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f200f80310000c00033003d
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c42t⟩
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  decide +kernel
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 102399267
noncomputable def c43t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc30f0c03203c803e03300310000c00003003d
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c43t⟩
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  decide +kernel
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 105455267
noncomputable def c44t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0f200f80fe00c4c3100030000330c0d
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c44t⟩
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  decide +kernel
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 105559267
noncomputable def c45t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f3fbc0303f80f200f8cfe30f4c31f0c40cc000300000c7c3d
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c45t⟩
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  decide +kernel
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 7788647267
noncomputable def c46tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc800f20c0c83c320ccc80ccc000c40f00000000300003300c31
noncomputable def c46tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c0fcf00f0c00cf0333c0c3e00cf83ff20f3c833f2000f80f3e
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c46t⟩
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tl.values = true := by
  decide +kernel
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tr.values = true := by
  decide +kernel
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 2) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 9068647267
noncomputable def c47tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c83032003c830f2000c403310000000cc033300f31
noncomputable def c47tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf00f0c00cf00f3c033e0cfc83ff2000f80f3e
noncomputable def c47t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c47tl c47tr
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c47t⟩
theorem c47tl_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tl.values = true := by
  decide +kernel
theorem c47tr_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tr.values = true := by
  decide +kernel
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 2) c47t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c47tl c47tr (by decide +kernel) c47tl_closed c47tr_closed
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 20588647267
noncomputable def c48tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c8003103cc400cc0000003c003f000ccc
noncomputable def c48tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc03c3003fc003e033c833f20ffc80f3e
noncomputable def c48t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c48tl c48tr
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 1 3 2 0x0), c48t⟩
theorem c48tl_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tl.values = true := by
  decide +kernel
theorem c48tr_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tr.values = true := by
  decide +kernel
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 2) c48t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c48tl c48tr (by decide +kernel) c48tl_closed c48tr_closed
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 7791847267
noncomputable def c49t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cc0f300c03e03f80c300c803130c400c000300003300f2
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c49t⟩
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  decide +kernel
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 15471847267
noncomputable def c50t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f0f0cc3ff3f80fe33f8c0303c8c31f0c40cc000300000c403e
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c50t⟩
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  decide +kernel
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 20591847267
noncomputable def c51t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c330fc03e03f8c0300c4c31000300003300f2
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c51t⟩
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  decide +kernel
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 2627047287
noncomputable def c52t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0c00f00c400003300f2
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c52t⟩
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  decide +kernel
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 3907047287
noncomputable def c53t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c003030c3c300c4032000000c03300f2
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c53t⟩
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  decide +kernel
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 14147055287
noncomputable def c54t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f20f0c0310000c00033000d
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c54t⟩
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  decide +kernel
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 14147063287
noncomputable def c55t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f20f0c0310000c00033000d
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c55t⟩
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  decide +kernel
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 14147071287
noncomputable def c56t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c03f03c8003030c031003400c0000c000330032
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c56t⟩
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  decide +kernel
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 14147079287
noncomputable def c57t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03c80030f0c0310000c00033000d
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c57t⟩
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  decide +kernel
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 14147095287
noncomputable def c58t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f20f0c0310000c00033000d
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c58t⟩
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  decide +kernel
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 14147103287
noncomputable def c59t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f20f0c0310000c00033000d
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c59t⟩
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  decide +kernel
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 14147111287
noncomputable def c60t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c03f03c8003030c031003400c0000c000330032
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c60t⟩
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  decide +kernel
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 14147119287
noncomputable def c61t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03c80030f0c0310000c00033000d
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c61t⟩
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  decide +kernel
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 14147135287
noncomputable def c62t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f20f0c0310000c00033003d
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c62t⟩
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  decide +kernel
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 14147151287
noncomputable def c63tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c80f2c0c403dc0f70cc3330c0c0000c000330031
noncomputable def c63tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ffcf0cfc333cb0030f0c03f
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c63t⟩
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tl.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tr.values = true := by
  decide +kernel
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 14147175287
noncomputable def c64t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f03c803d0cf43c300c4cc00330f000000c000300331
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c64t⟩
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  decide +kernel
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 14147191287
noncomputable def c65t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f20f0c0310000c00033003d
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c65t⟩
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  decide +kernel
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 14147199287
noncomputable def c66t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c300fc0f2000c0c303300310000c00003003d
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c66t⟩
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  decide +kernel
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 15430247287
noncomputable def c67t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0ce000c3c300c4c31000000c03300f2
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c67t⟩
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  decide +kernel
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 15436647287
noncomputable def c68t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c300fc00300380ce030cc3100c80cc000000c00c40f2
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c68t⟩
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  decide +kernel
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 15439847287
noncomputable def c69t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0ce0f0cc3100000cc00c40f2
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c69t⟩
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  decide +kernel
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 15446247287
noncomputable def c70tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc430f1030c43c310ccc40ccc000c40f00000000300003303031
noncomputable def c70tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc0f3f00f0c003f030fc0cce00f3800f20cfc43ff1003380fce
noncomputable def c70t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c70tl c70tr
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c70t⟩
theorem c70tl_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tl.values = true := by
  decide +kernel
theorem c70tr_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tr.values = true := by
  decide +kernel
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 2) c70t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c70tl c70tr (by decide +kernel) c70tl_closed c70tr_closed
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 15449447287
noncomputable def c71tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc40f310c3c43cf1000c430310000000cc033300331
noncomputable def c71tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f00f0c003f00cfc03ce003c80cf2003380fce
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c71t⟩
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tl.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tr.values = true := by
  decide +kernel
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 2) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 15452647287
noncomputable def c72t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0c003f0030c00ce0000c0cc300cc800310c0c4030c00000000c0033000f2
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c72t⟩
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 2) c72t.values = true := by
  decide +kernel
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 15455847287
noncomputable def c73tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f10f3c40331000c4303103cc40fc0003300cc00000000c000f000ccc
noncomputable def c73tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc0f3f03c0c03c3000fc03ce03f380cf20ffc400f2003380303
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c73t⟩
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tl.values = true := by
  decide +kernel
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tr.values = true := by
  decide +kernel
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 2) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 15471847287
noncomputable def c74t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fc3c333fbcfe00ffc3103c803100000cc30c40fe
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c74t⟩
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  decide +kernel
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 15478247287
noncomputable def c75tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc400310c0c400cc0000003c003f000ccc
noncomputable def c75tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc03c3000fc00fe0ffc400f2033c80ffe
noncomputable def c75t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c75tl c75tr
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 1 3 2 0x0), c75t⟩
theorem c75tl_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tl.values = true := by
  decide +kernel
theorem c75tr_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tr.values = true := by
  decide +kernel
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 2) c75t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c75tl c75tr (by decide +kernel) c75tl_closed c75tr_closed
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 15487847287
noncomputable def c76t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0fe0f0cc3100000cc00c40f2
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c76t⟩
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  decide +kernel
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 18006247287
noncomputable def c77tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf33000cc033300c0c0f0c0000c0f03030300f3000030003000000030003c00033000c300
noncomputable def c77tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc3cc33f30cf0c33030c30c30330cf30330c0c33033c00cc0030c00c03030030c
noncomputable def c77tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12) c77tlll c77tllr
noncomputable def c77tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0c4cc31f30c40c313c0c7f031c30c70031f33300031c3330c0ccf03300ccc333303031
noncomputable def c77tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cf2fc3c80cf20c3c8c0f2f03c8f0f2003c8f331fccc70331ff0c403310ccc700f2
noncomputable def c77tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c77tlrl c77tlrr
noncomputable def c77tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196812) c77tll c77tlr
noncomputable def c77trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300c3003fc00c00033f33bfccec000f0ccefc3380cce0c33bccf20033b00ce3c3383cce
noncomputable def c77trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccc30330f0cc30c30cc0c3f030ff0c30030c3303fcc0c03030f00ffc03c0c0f00c3
noncomputable def c77trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199683) c77trll c77trlr
noncomputable def c77trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f0fc0c3fc30fcf03f000ff003ffc0fcf3c3f0f0c33c3c0f0c3cc3ff30c03c330f0ff3c3
noncomputable def c77trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3ff0cffcf3ff00ffcfcffff3ff03fffc3fc30ff3c3fcf33f00cff033ffccfc3cff
noncomputable def c77trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261183) c77trrl c77trrr
noncomputable def c77tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249027) c77trl c77trr
noncomputable def c77t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c77tl c77tr
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 7 3 2 0x3f3c3f0cc00), c77t⟩
theorem c77tlll_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tlll.values = true := by
  decide +kernel
theorem c77tllr_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tllr.values = true := by
  decide +kernel
theorem c77tll_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12) c77tlll c77tllr (by decide +kernel) c77tlll_closed c77tllr_closed
theorem c77tlrl_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tlrl.values = true := by
  decide +kernel
theorem c77tlrr_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tlrr.values = true := by
  decide +kernel
theorem c77tlr_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c77tlrl c77tlrr (by decide +kernel) c77tlrl_closed c77tlrr_closed
theorem c77tl_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196812) c77tll c77tlr (by decide +kernel) c77tll_closed c77tlr_closed
theorem c77trll_closed : every (GhostNGram.checkLocal c77M c77S 2) c77trll.values = true := by
  decide +kernel
theorem c77trlr_closed : every (GhostNGram.checkLocal c77M c77S 2) c77trlr.values = true := by
  decide +kernel
theorem c77trl_closed : every (GhostNGram.checkLocal c77M c77S 2) c77trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199683) c77trll c77trlr (by decide +kernel) c77trll_closed c77trlr_closed
theorem c77trrl_closed : every (GhostNGram.checkLocal c77M c77S 2) c77trrl.values = true := by
  decide +kernel
theorem c77trrr_closed : every (GhostNGram.checkLocal c77M c77S 2) c77trrr.values = true := by
  decide +kernel
theorem c77trr_closed : every (GhostNGram.checkLocal c77M c77S 2) c77trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261183) c77trrl c77trrr (by decide +kernel) c77trrl_closed c77trrr_closed
theorem c77tr_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249027) c77trl c77trr (by decide +kernel) c77trl_closed c77trr_closed
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 2) c77t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c77tl c77tr (by decide +kernel) c77tl_closed c77tr_closed
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 18009447287
noncomputable def c78tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x85014d84000026ca544d80000906c5d360000241b000086e035474000200085507144de0026d43c0000000000801840a00000200513280000080174de0026d43c
noncomputable def c78tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x137940026e04e2144db80d75e944d80026cf425d360009b3d0802140026e04e5d37826e035440000002147027944c00026ca4000809b80d515137826e0354400006e035d22
noncomputable def c78tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 146316650912553) c78tll c78tlr
noncomputable def c78trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x178d709b8133700852035d8d3c0214000093170085026e04cdd48d709b813374d8400000282c851300000a0b8d74db80d75e800000851c80300002035d200de51300000a0b
noncomputable def c78trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x85130026d8838d74c009b620c85236e0357777948db80d5dde35e36e0357777944c26cf798e35d309b3de635235e035d8d3d78d780d7634f2144c26cf798d37940000936f
noncomputable def c78tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 342585932997455) c78trl c78trr
noncomputable def c78t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 533346589564282) c78tl c78tr
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x9b80009b6e0340085000080000), (unpackWindows 17 3 6 0x235e37948c85235d37944de5d36144d85e35d48d74de5002148d74de5132144d3610000200000), c78t⟩
theorem c78tll_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tll.values = true := by
  decide +kernel
theorem c78tlr_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tlr.values = true := by
  decide +kernel
theorem c78tl_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 146316650912553) c78tll c78tlr (by decide +kernel) c78tll_closed c78tlr_closed
theorem c78trl_closed : every (GhostNGram.checkLocal c78M c78S 2) c78trl.values = true := by
  decide +kernel
theorem c78trr_closed : every (GhostNGram.checkLocal c78M c78S 2) c78trr.values = true := by
  decide +kernel
theorem c78tr_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 342585932997455) c78trl c78trr (by decide +kernel) c78trl_closed c78trr_closed
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 2) c78t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 533346589564282) c78tl c78tr (by decide +kernel) c78tl_closed c78tr_closed
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 18038247287
noncomputable def c79tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x24f50ab764800102add90000432b764083d42add920004004581c000000004020f5000010093d400004000045d9581c
noncomputable def c79tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15278002aa900000008a0400056ecaa1441e000aaa60f55d9595c93d4cadd9220f5005595c93d401565724f55d9595c
noncomputable def c79tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2264843122248) c79tll c79tlr
noncomputable def c79trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32a740302217656ef9ea95d95bbe0000229d00c0880055bbe549f5bb2aa4000004538200017654e09ea90055bbe
noncomputable def c79trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ea956ec7d7549ecadd4cdea900027d702215bb1f5d5278ab7533549e000142c0880002797441e2add4cd107b2b7533
noncomputable def c79tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1170244371723) c79trl c79trr
noncomputable def c79t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1170335517353) c79tl c79tr
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x656e2adeeca8055add801140010000), (unpackWindows 8 3 5 0x7aa40441527a20f93d507a80040000), c79t⟩
theorem c79tll_closed : every (GhostNGram.checkLocal c79M c79S 2) c79tll.values = true := by
  decide +kernel
theorem c79tlr_closed : every (GhostNGram.checkLocal c79M c79S 2) c79tlr.values = true := by
  decide +kernel
theorem c79tl_closed : every (GhostNGram.checkLocal c79M c79S 2) c79tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2264843122248) c79tll c79tlr (by decide +kernel) c79tll_closed c79tlr_closed
theorem c79trl_closed : every (GhostNGram.checkLocal c79M c79S 2) c79trl.values = true := by
  decide +kernel
theorem c79trr_closed : every (GhostNGram.checkLocal c79M c79S 2) c79trr.values = true := by
  decide +kernel
theorem c79tr_closed : every (GhostNGram.checkLocal c79M c79S 2) c79tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1170244371723) c79trl c79trr (by decide +kernel) c79trl_closed c79trr_closed
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 2) c79t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1170335517353) c79tl c79tr (by decide +kernel) c79tl_closed c79tr_closed
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 70255427
noncomputable def c80t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3383c33034c3100340f203f003c30f0c000003000f000031
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c80t⟩
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  decide +kernel
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 73455427
noncomputable def c81t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3383c30034c0d03c80fc00c7c00000300030f0c31
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c81t⟩
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  decide +kernel
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 76655427
noncomputable def c82tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4c3c03f3c000003000300003c
noncomputable def c82tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0ce030c0f20034c0d00c800e
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c82t⟩
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tl.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tr.values = true := by
  decide +kernel
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 86255427
noncomputable def c83tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cfc030c0f3003000003000f003300
noncomputable def c83tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33c340f20338f3103f003130c4c0d
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c83t⟩
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tl.values = true := by
  decide +kernel
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tr.values = true := by
  decide +kernel
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 89455427
noncomputable def c84tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cc303cc030f33000003000f003f00
noncomputable def c84tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33c340f20338f3100c4c310cc4c0d
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c84t⟩
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tl.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tr.values = true := by
  decide +kernel
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 92655427
noncomputable def c85tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c00f0c3c33000c0c303cc03c00300cc00c000003000f003f00
noncomputable def c85tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c303c8f0d0cc80ce3034f310034c3103f00310cc430d
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c85t⟩
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tl.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tr.values = true := by
  decide +kernel
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 95855427
noncomputable def c86tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf30c0f300c3ccc03f000003000f0000c0
noncomputable def c86tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0f203383033cc4c0d00c4c310cc4f0d
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c86t⟩
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tl.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tr.values = true := by
  decide +kernel
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 102255427
noncomputable def c87t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0f0cc3130340f230f00fc0003000f000031
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c87t⟩
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  decide +kernel
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 105455427
noncomputable def c88t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0f0cc3130340f230f00fc0003000f000031
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c88t⟩
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  decide +kernel
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 118255427
noncomputable def c89tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf030c0f3033000003000f003f00
noncomputable def c89tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f00fc33f0f3cff00c3cf0f3f3c
noncomputable def c89tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13248) c89tll c89tlr
noncomputable def c89trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc43313cc4c313ff3ffc00c7c31
noncomputable def c89trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccfef3f80f2f034f0dfc340fe
noncomputable def c89tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c89trl c89trr
noncomputable def c89t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c89tl c89tr
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c89t⟩
theorem c89tll_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tll.values = true := by
  decide +kernel
theorem c89tlr_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tlr.values = true := by
  decide +kernel
theorem c89tl_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13248) c89tll c89tlr (by decide +kernel) c89tll_closed c89tlr_closed
theorem c89trl_closed : every (GhostNGram.checkLocal c89M c89S 1) c89trl.values = true := by
  decide +kernel
theorem c89trr_closed : every (GhostNGram.checkLocal c89M c89S 1) c89trr.values = true := by
  decide +kernel
theorem c89tr_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c89trl c89trr (by decide +kernel) c89trl_closed c89trr_closed
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c89tl c89tr (by decide +kernel) c89tl_closed c89tr_closed
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 121455427
noncomputable def c90tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8de200014a197600005288dd800014a1978800052800100116a700044df9a9c000000004011588000508022a000a2511560000528
noncomputable def c90tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x65e337ceef19764df3bbc8dd937ceef1158cdf3bbc65e2054eef23788153bbc65d8054eef23760153bbc4562054eef11564df3bbc
noncomputable def c90tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1191317945276) c90tlll c90tllr
noncomputable def c90tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbb2ef9be332b1baa6f8ccbc6ea9be332acbbe6f8ccbc6e002a332acbaa6f8ccab2e002a332ecb800a8ccac6e002a332ecbaa6f8cc
noncomputable def c90tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xac6e002a6c408a800a9b1ab2e002a6c6ecb800a9b100000008a040002a6fca1bc6ef9be33008aaa6f8e4022af9be3900003e6fca1
noncomputable def c90tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2962384943308) c90tlrl c90tlrr
noncomputable def c90tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2437609896892) c90tll c90tlr
noncomputable def c90trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbc6ef9be6c6acbbe6f9b1bb2ef9be6c6b1bbe6f9b1ac6ea9be6c6f1baa6f9b1022aa9be6c6acbaa6f9b1bb2ea9be6c408abe6f9b1
noncomputable def c90trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x22af9bd916ecbaa6f645ac6ea9bd916f1baa6f645bc6e002991408aaa6f645ab2e0029916ecb800a645ac6e0029916acbaa6f645
noncomputable def c90trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 37178353221) c90trll c90trlr
noncomputable def c90trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8dd8054df780044df37d64558054df7997601537de00000114e080004df9382bb2ef9bd916b1bbe6f645bc6ef9bd91400401537d6
noncomputable def c90trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xfc9d00d978cdf37de8de337cdf7800008a740365d937cdf7a3764df37de65e2054df7a37881537de455937cdf79158cdf37de
noncomputable def c90trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1191989032926) c90trrl c90trrr
noncomputable def c90tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2940910106181) c90trl c90trr
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3237197425073) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4df99be6054df37aa6f001401140010000), (unpackWindows 13 3 5 0x5e37ac6f765eacb81158de2cbc5158c6ec65d88ab00040000), c90t⟩
theorem c90tlll_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tlll.values = true := by
  decide +kernel
theorem c90tllr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tllr.values = true := by
  decide +kernel
theorem c90tll_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1191317945276) c90tlll c90tllr (by decide +kernel) c90tlll_closed c90tllr_closed
theorem c90tlrl_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tlrl.values = true := by
  decide +kernel
theorem c90tlrr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tlrr.values = true := by
  decide +kernel
theorem c90tlr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2962384943308) c90tlrl c90tlrr (by decide +kernel) c90tlrl_closed c90tlrr_closed
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2437609896892) c90tll c90tlr (by decide +kernel) c90tll_closed c90tlr_closed
theorem c90trll_closed : every (GhostNGram.checkLocal c90M c90S 2) c90trll.values = true := by
  decide +kernel
theorem c90trlr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90trlr.values = true := by
  decide +kernel
theorem c90trl_closed : every (GhostNGram.checkLocal c90M c90S 2) c90trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 37178353221) c90trll c90trlr (by decide +kernel) c90trll_closed c90trlr_closed
theorem c90trrl_closed : every (GhostNGram.checkLocal c90M c90S 2) c90trrl.values = true := by
  decide +kernel
theorem c90trrr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90trrr.values = true := by
  decide +kernel
theorem c90trr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1191989032926) c90trrl c90trrr (by decide +kernel) c90trrl_closed c90trrr_closed
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2940910106181) c90trl c90trr (by decide +kernel) c90trl_closed c90trr_closed
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 2) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3237197425073) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 124655427
noncomputable def c91tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff0031f3f03fc3ff3c3c03f3c00000300030f0cfc
noncomputable def c91tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83c3f3f83fe3ff83f203fbc0df0c4c0d03c8cfe
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c91t⟩
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tl.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tr.values = true := by
  decide +kernel
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 127855427
noncomputable def c92t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0f0cc3130340f230f00fc0003000f000031
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c92t⟩
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  decide +kernel
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 5187063427
noncomputable def c93t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0f0ccf2000c00f3034031c0c4c3c0003c0003f00f2
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c93t⟩
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  decide +kernel
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 7747063427
noncomputable def c94tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f0fc0ff00c3cfc00cc00003c000c03cc0
noncomputable def c94tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310ff0ffcfff0cfc3cf3f3c03f3cfc
noncomputable def c94tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c94tll c94tlr
noncomputable def c94trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc37c0d0c34f0d0fc73f1ccc40f1c3c4c0d
noncomputable def c94trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f0c3cf3f3cff233cbcf20fcbff2
noncomputable def c94tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c94trl c94trr
noncomputable def c94t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c94tl c94tr
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c94t⟩
theorem c94tll_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tll.values = true := by
  decide +kernel
theorem c94tlr_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tlr.values = true := by
  decide +kernel
theorem c94tl_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c94tll c94tlr (by decide +kernel) c94tll_closed c94tlr_closed
theorem c94trl_closed : every (GhostNGram.checkLocal c94M c94S 1) c94trl.values = true := by
  decide +kernel
theorem c94trr_closed : every (GhostNGram.checkLocal c94M c94S 1) c94trr.values = true := by
  decide +kernel
theorem c94tr_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c94trl c94trr (by decide +kernel) c94trl_closed c94trr_closed
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c94tl c94tr (by decide +kernel) c94tl_closed c94tr_closed
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 9027063427
noncomputable def c95tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cc00003c00fc03fc0
noncomputable def c95tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333100c70310cc4ffc33f3cfc0ff3ffc
noncomputable def c95tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c95tll c95tlr
noncomputable def c95trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf20c34f0dfc34c0dc3c43f1cfc7c0d
noncomputable def c95trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3fff2f3c83f23fc83c3
noncomputable def c95tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c95trl c95trr
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c95t⟩
theorem c95tll_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tll.values = true := by
  decide +kernel
theorem c95tlr_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tlr.values = true := by
  decide +kernel
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c95tll c95tlr (by decide +kernel) c95tll_closed c95tlr_closed
theorem c95trl_closed : every (GhostNGram.checkLocal c95M c95S 1) c95trl.values = true := by
  decide +kernel
theorem c95trr_closed : every (GhostNGram.checkLocal c95M c95S 1) c95trr.values = true := by
  decide +kernel
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c95trl c95trr (by decide +kernel) c95trl_closed c95trr_closed
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 11587063427
noncomputable def c96tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3c3cf03c0ff00c3cfc000c00003c000c03cc0
noncomputable def c96tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc4031c0c43310ff0ffc03f0cfcf3f3ffc
noncomputable def c96tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c96tll c96tlr
noncomputable def c96trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff2000ccf2f3c8ff23c37f0dcfc4c0df0340f2
noncomputable def c96trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3ff0f0f3cfcff03c30f0f0c00f303cf0f
noncomputable def c96tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c96trl c96trr
noncomputable def c96t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c96tl c96tr
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c96t⟩
theorem c96tll_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tll.values = true := by
  decide +kernel
theorem c96tlr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tlr.values = true := by
  decide +kernel
theorem c96tl_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c96tll c96tlr (by decide +kernel) c96tll_closed c96tlr_closed
theorem c96trl_closed : every (GhostNGram.checkLocal c96M c96S 1) c96trl.values = true := by
  decide +kernel
theorem c96trr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96trr.values = true := by
  decide +kernel
theorem c96tr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c96trl c96trr (by decide +kernel) c96trl_closed c96trr_closed
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c96tl c96tr (by decide +kernel) c96tl_closed c96tr_closed
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 20547063427
noncomputable def c97tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3fc030f3cc00003c00fc003c0
noncomputable def c97tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4ffcfff3cfcfcf00fc33f03fc
noncomputable def c97tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c97tll c97tlr
noncomputable def c97trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc37c0d3c373f10cc7331c3c4c0d
noncomputable def c97trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffff233cbcf23fc83c3
noncomputable def c97tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c97trl c97trr
noncomputable def c97t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c97tl c97tr
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c97t⟩
theorem c97tll_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tll.values = true := by
  decide +kernel
theorem c97tlr_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tlr.values = true := by
  decide +kernel
theorem c97tl_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c97tll c97tlr (by decide +kernel) c97tll_closed c97tlr_closed
theorem c97trl_closed : every (GhostNGram.checkLocal c97M c97S 1) c97trl.values = true := by
  decide +kernel
theorem c97trr_closed : every (GhostNGram.checkLocal c97M c97S 1) c97trr.values = true := by
  decide +kernel
theorem c97tr_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c97trl c97trr (by decide +kernel) c97trl_closed c97trr_closed
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c97tl c97tr (by decide +kernel) c97tl_closed c97tr_closed
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 21827063427
noncomputable def c98tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x4d86d3000357851133a260000015b5c00000835745f6c71b4e16c0000013340086d30003578510e8986c00000131400021b0000024c51385b4c0000002000000000000000802261b4c0000002000086d30000002820000020000215b1c
noncomputable def c98tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x86ce00000034a533a2700000014358986ce0000003425385b38000000d0900000000d5d17c85b4d86c03574537c3a2714000000140586d360d5d17db5c61b4e100000d6d7086d360d5d17db5c00021b00d5d14df0000000000008501
noncomputable def c98tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 607203372294167388) c98tll c98tlr
noncomputable def c98trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x21b00000d5ce8e8986c00003573a4d86d300d5d13a1400000000021470200000035745f1c09b4ce88000035c5d6d33a200d5d17d85b4e16c000008e4d61b4ce0003578914e8986c000008e4d00021b00000a3934021b4c035744e85
noncomputable def c98trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x61b4e100035745bdb4ce8800055d87300000800035745bd33a260000d5d16f21b4e100035745bc000001745f1c8030086d35d17d760ed86d338d5d17d78a4ce89c0000055d4886d338d5d17d78a000000002147200d361b4d745f5d83b
noncomputable def c98tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1967535101097236282) c98trl c98trr
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 607198149627732549) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 4 6 0x35745f00035700d5d100000d000085000005000002000000), (unpackWindows 17 4 6 0x6d33a261b4e121b4e14ce89c6d385b3a261b6d361b00021b4ce89861b4d821b4d84d86d30086d361b4ce21b4ce000008000000), c98t⟩
theorem c98tll_closed : every (GhostNGram.checkLocal c98M c98S 3) c98tll.values = true := by
  decide +kernel
theorem c98tlr_closed : every (GhostNGram.checkLocal c98M c98S 3) c98tlr.values = true := by
  decide +kernel
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 3) c98tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 607203372294167388) c98tll c98tlr (by decide +kernel) c98tll_closed c98tlr_closed
theorem c98trl_closed : every (GhostNGram.checkLocal c98M c98S 3) c98trl.values = true := by
  decide +kernel
theorem c98trr_closed : every (GhostNGram.checkLocal c98M c98S 3) c98trr.values = true := by
  decide +kernel
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 3) c98tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1967535101097236282) c98trl c98trr (by decide +kernel) c98trl_closed c98trr_closed
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 3) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 607198149627732549) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 1347079427
noncomputable def c99tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3034031c0c40fc0003c0030f30fc
noncomputable def c99tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3cfc30f3c3c3c3c8cf2c00f3c3
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c99t⟩
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tl.values = true := by
  decide +kernel
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tr.values = true := by
  decide +kernel
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 2627079427
noncomputable def c100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd00c703130340fc0003c0030f30fc
noncomputable def c100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf3f0c00f0f3c3c3c3c8cf2c00f3c3
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c100t⟩
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tl.values = true := by
  decide +kernel
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tr.values = true := by
  decide +kernel
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 5187079427
noncomputable def c101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cb03130340f203f30fc0003c0030f0031
noncomputable def c101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf003c0cf0f3f3c3000f0030f0cfc3
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c101t⟩
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tl.values = true := by
  decide +kernel
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tr.values = true := by
  decide +kernel
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 7747079427
noncomputable def c102tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x228100015860a06ee67375e400001bac3082ee60b75e4045e7bac158008bd61899400100116e71179800050800000000402ee60000100022e000a6500044305b9c
noncomputable def c102tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x40b7585f0011cdd617d177000062b0000229d00c00060a740345ddbac18ac0004305382022e016eae808bd60a74d45ddbaf36c408b800a74d00000114e0808bd79baba
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1200174935473) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1baf2bcd805bac31cdd45baeeb0860a01140010000), (unpackWindows 4 3 5 0x22e8bb80040000), c102t⟩
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tl.values = true := by
  decide +kernel
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tr.values = true := by
  decide +kernel
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 2) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1200174935473) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 9027079427
noncomputable def c103tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1179c335d4065e70cd75000045619b9c45e62cd75019798b35d4065e6000142008b800299400000000402ee6000010045e600014200040045b9c
noncomputable def c103tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x65dd9ac32c51770002cb165dc000b2c517766b0cb1732f9ac27900000002281bb995866f51ccb80029e4022f9ac279000066b0ca1
noncomputable def c103tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3222836452308) c103tll c103tlr
noncomputable def c103trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x229d00dccb8059aba022f5866ae9ccbd619aba00000114e080005619382732e0029d3408be6ba74d732f9ae9d3408b8059aba
noncomputable def c103trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x65dd0cd59ad1770b3566b65dc2cd59ad177433566bbb982cd617c004433585f45dc00018ad977000062b00102cd617eee6433585f
noncomputable def c103tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70415363) c103trl c103trr
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 37446788941) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xac32016619a8b35cd6001140010000), (unpackWindows 7 3 5 0xe65c08bb2ee45dd77300040000), c103t⟩
theorem c103tll_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tll.values = true := by
  decide +kernel
theorem c103tlr_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tlr.values = true := by
  decide +kernel
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3222836452308) c103tll c103tlr (by decide +kernel) c103tll_closed c103tlr_closed
theorem c103trl_closed : every (GhostNGram.checkLocal c103M c103S 2) c103trl.values = true := by
  decide +kernel
theorem c103trr_closed : every (GhostNGram.checkLocal c103M c103S 2) c103trr.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70415363) c103trl c103trr (by decide +kernel) c103trl_closed c103trr_closed
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 2) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 37446788941) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 10307079427
noncomputable def c104tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03103cf000fc000c433c00000300003c000303c
noncomputable def c104tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c0cc300f0c30f203c340f32003c8c003
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c104t⟩
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tl.values = true := by
  decide +kernel
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tr.values = true := by
  decide +kernel
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 2) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 11587079427
noncomputable def c105tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbbb5ccd7902ee60059bd400342cd7902eed0b35e400035ccd790008b800299400100116e71179800050800000000402ee6000010065e600014200045799b9c
noncomputable def c105tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x22e0029d35ccb800a74d00000008a051770002cb165dc000b2c59798b3557045e7ccd55c1ccbe6bc9e4732e000a79008be6bc9e445e62cd55c1979f335570
noncomputable def c105tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3222927940564) c105tll c105tlr
noncomputable def c105trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x229d00c0007327403732e0166ae808bd799aba732f5e66ae8000004538200015e64e0917766bcce9732f9aa9d3400066bcce965dd9af33a408b8059aba
noncomputable def c105trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x11ccd617eee6733585f65dd9ac34cc0040b3585fbb982cd617d177733562b65ddccd58ad1770b3562b45dc00018ad977000062b65dc2cd58ad17766b0d33
noncomputable def c105tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 107679011) c105trl c105trr
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 37554399053) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xcd795e6402cf335166a01140010000), (unpackWindows 7 3 5 0xe65c08bb2ee45dd77300040000), c105t⟩
theorem c105tll_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tll.values = true := by
  decide +kernel
theorem c105tlr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tlr.values = true := by
  decide +kernel
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3222927940564) c105tll c105tlr (by decide +kernel) c105tll_closed c105tlr_closed
theorem c105trl_closed : every (GhostNGram.checkLocal c105M c105S 2) c105trl.values = true := by
  decide +kernel
theorem c105trr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105trr.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 107679011) c105trl c105trr (by decide +kernel) c105trl_closed c105trr_closed
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 2) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 37554399053) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part083
