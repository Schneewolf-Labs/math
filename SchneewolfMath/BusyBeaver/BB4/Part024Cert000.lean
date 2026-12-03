import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part024
noncomputable def c0M : Machine 4 := unpackMachine4 755939207
noncomputable def c0tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0400130040c00000c003c00cc0
noncomputable def c0tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc33e00cc002330403d0cf403e
noncomputable def c0t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c0tl c0tr
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c0t⟩
theorem c0tl_closed : every (GhostNGram.checkLocal c0M c0S 1) c0tl.values = true := by
  decide +kernel
theorem c0tr_closed : every (GhostNGram.checkLocal c0M c0S 1) c0tr.values = true := by
  decide +kernel
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c0tl c0tr (by decide +kernel) c0tl_closed c0tr_closed
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 759139267
noncomputable def c1tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3003d00008c0c10030700c1000f40001c0004300c000003000cc0303001
noncomputable def c1tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f3303cf0033c00f80033003cc3302ccc0b030230008030230c08003e
noncomputable def c1t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c1tl c1tr
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c1t⟩
theorem c1tl_closed : every (GhostNGram.checkLocal c1M c1S 2) c1tl.values = true := by
  decide +kernel
theorem c1tr_closed : every (GhostNGram.checkLocal c1M c1S 2) c1tr.values = true := by
  decide +kernel
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 2) c1t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c1tl c1tr (by decide +kernel) c1tl_closed c1tr_closed
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 759139287
noncomputable def c2tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf403dc0f70c13c040c133070013c3000133000003000f003030c01
noncomputable def c2tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf33303cf033ccf80330ccf03e3c0803e0c08002c008c02cc0833e
noncomputable def c2t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c2tl c2tr
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c2t⟩
theorem c2tl_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tl.values = true := by
  decide +kernel
theorem c2tr_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tr.values = true := by
  decide +kernel
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c2tl c2tr (by decide +kernel) c2tl_closed c2tr_closed
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 759139467
noncomputable def c3tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3df00f7300100304f0c10c0f00001000003000cc0003001
noncomputable def c3tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc333e000cfc03300c08003e033f400023c00bc03e
noncomputable def c3t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c3tl c3tr
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c3t⟩
theorem c3tl_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tl.values = true := by
  decide +kernel
theorem c3tr_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tr.values = true := by
  decide +kernel
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 2) c3t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c3tl c3tr (by decide +kernel) c3tl_closed c3tr_closed
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 759139487
noncomputable def c4tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f7c01030403d30f00010000c00f000c01
noncomputable def c4tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc3e00cfc330c0803e33f7cfd0008c3e
noncomputable def c4t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c4tl c4tr
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4t⟩
theorem c4tl_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tl.values = true := by
  decide +kernel
theorem c4tr_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tr.values = true := by
  decide +kernel
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c4tl c4tr (by decide +kernel) c4tl_closed c4tr_closed
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 17402339207
noncomputable def c5tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300200f703d000b0010000c000004c01
noncomputable def c5tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f00cf03300fc03e030b0c2330b03e
noncomputable def c5t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c5tl c5tr
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c5t⟩
theorem c5tl_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tl.values = true := by
  decide +kernel
theorem c5tr_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tr.values = true := by
  decide +kernel
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c5tl c5tr (by decide +kernel) c5tl_closed c5tr_closed
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 18682339207
noncomputable def c6tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f8c3ef0f83c200080c200f8c3df00403d00040003003c003007c3d
noncomputable def c6tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3fc03f30cfc33fffbcfe0ff8ffe00ccc3f
noncomputable def c6t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c6tl c6tr
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c6t⟩
theorem c6tl_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tl.values = true := by
  decide +kernel
theorem c6tr_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tr.values = true := by
  decide +kernel
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c6tl c6tr (by decide +kernel) c6tl_closed c6tr_closed
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 21242339207
noncomputable def c7tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3304c010c04f010300cc00000c003c00001
noncomputable def c7tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f00cc33300fc03e0cf4002030833e
noncomputable def c7t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c7tl c7tr
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c7t⟩
theorem c7tl_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tl.values = true := by
  decide +kernel
theorem c7tr_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tr.values = true := by
  decide +kernel
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c7tl c7tr (by decide +kernel) c7tl_closed c7tr_closed
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 765539227
noncomputable def c8t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc03d000803e303000100030003000c01
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c8t⟩
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  decide +kernel
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 765539247
noncomputable def c9tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x8c0100f703df0300010000c003033001
noncomputable def c9tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3cccf3c0f8033300bc0200fb033
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c9t⟩
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tl.values = true := by
  decide +kernel
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tr.values = true := by
  decide +kernel
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 765539267
noncomputable def c10tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x8c0100f703df0300010000c003033001
noncomputable def c10tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3cccf3c0f8033300bc0200fb033
noncomputable def c10t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c10tl c10tr
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c10t⟩
theorem c10tl_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tl.values = true := by
  decide +kernel
theorem c10tr_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tr.values = true := by
  decide +kernel
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c10tl c10tr (by decide +kernel) c10tl_closed c10tr_closed
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 765539287
noncomputable def c11tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x8c0100f703df0300010000c003033001
noncomputable def c11tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3cccf3c0f8033300bc0200fb033
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c11t⟩
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tl.values = true := by
  decide +kernel
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tr.values = true := by
  decide +kernel
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 765539467
noncomputable def c12tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x8c0100f703df0f00010000c0030f3001
noncomputable def c12tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3cccf3c0f8033300bc0200fb033
noncomputable def c12t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c12tl c12tr
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c12t⟩
theorem c12tl_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tl.values = true := by
  decide +kernel
theorem c12tr_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tr.values = true := by
  decide +kernel
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c12tl c12tr (by decide +kernel) c12tl_closed c12tr_closed
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 704771207
noncomputable def c13t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc33300f433d0008cc00004f000000c000300301
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c13t⟩
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  decide +kernel
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 714379227
noncomputable def c14t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3303cc30200f400200380013004c00000300030300c1
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c14t⟩
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  decide +kernel
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 733579227
noncomputable def c15t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3303cc30200f400200380013004c00000300030300c1
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c15t⟩
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  decide +kernel
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 765579227
noncomputable def c16t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3303cc30200f400200f80013004c00000300030300c1
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c16t⟩
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  decide +kernel
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 733579247
noncomputable def c17tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3f30fc03030f0c3c03f000000c00f000cc0
noncomputable def c17tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f73c13f0403dc304cc1c00730103043c1
noncomputable def c17tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c17tll c17tlr
noncomputable def c17trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33023c0b0023008302c3f73fd0cf733d03f4002
noncomputable def c17trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f330cc333cc38033c0cf333
noncomputable def c17tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c17trl c17trr
noncomputable def c17t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c17tl c17tr
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c17t⟩
theorem c17tll_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tll.values = true := by
  decide +kernel
theorem c17tlr_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tlr.values = true := by
  decide +kernel
theorem c17tl_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c17tll c17tlr (by decide +kernel) c17tll_closed c17tlr_closed
theorem c17trl_closed : every (GhostNGram.checkLocal c17M c17S 1) c17trl.values = true := by
  decide +kernel
theorem c17trr_closed : every (GhostNGram.checkLocal c17M c17S 1) c17trr.values = true := by
  decide +kernel
theorem c17tr_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c17trl c17trr (by decide +kernel) c17trl_closed c17trr_closed
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c17tl c17tr (by decide +kernel) c17tl_closed c17tr_closed
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 765579247
noncomputable def c18tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2201002e2dd31d017b8b74c74bdee2dd31d2ec8800296c000000004022c8800010001a20001020068800896c
noncomputable def c18tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f7c005b7516458000b7140030008dc505f0016dd46ec8805ba310000046e864d19000052101a2016e8c4d160002dc5
noncomputable def c18tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1724697806089) c18tll c18tlr
noncomputable def c18trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f7b8b6e662bb22002992800b8b6e66205ee2db998af760b74ec600008dd0c080030b74ec605d82dd3b18068800a64a
noncomputable def c18trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3011b8d3bdefba76ecc176005b8bbbdd8016e2ec00bee9dbb30001ba76e6cd1600008ab645800022ac17bee9dbb3
noncomputable def c18tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805316755) c18trl c18trr
noncomputable def c18t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 279298) c18tl c18tr
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x8d805b16e800200010000), (unpackWindows 11 3 5 0x17bdc17b8017bb220346f7602ec645868b00030000), c18t⟩
theorem c18tll_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tll.values = true := by
  decide +kernel
theorem c18tlr_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tlr.values = true := by
  decide +kernel
theorem c18tl_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1724697806089) c18tll c18tlr (by decide +kernel) c18tll_closed c18tlr_closed
theorem c18trl_closed : every (GhostNGram.checkLocal c18M c18S 2) c18trl.values = true := by
  decide +kernel
theorem c18trr_closed : every (GhostNGram.checkLocal c18M c18S 2) c18trr.values = true := by
  decide +kernel
theorem c18tr_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805316755) c18trl c18trr (by decide +kernel) c18trl_closed c18trr_closed
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 2) c18t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 279298) c18tl c18tr (by decide +kernel) c18tl_closed c18tr_closed
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 704779267
noncomputable def c19tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00f40002c0304c0c1000f40001c0004300c000003000cc03000c1
noncomputable def c19tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f3303cc0033c00cc00f330c083302300080302c0c0b3302
noncomputable def c19t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c19tl c19tr
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c19t⟩
theorem c19tl_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tl.values = true := by
  decide +kernel
theorem c19tr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tr.values = true := by
  decide +kernel
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 2) c19t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c19tl c19tr (by decide +kernel) c19tl_closed c19tr_closed
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 707979287
noncomputable def c20tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0f4cc100f40c10c07301c3040013030f0c03000003000f003303001
noncomputable def c20tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3cccc0f3c0cf30e00cc3333c08302cc0b002ccf4002300830e
noncomputable def c20t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c20tl c20tr
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c20t⟩
theorem c20tl_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tl.values = true := by
  decide +kernel
theorem c20tr_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tr.values = true := by
  decide +kernel
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c20tl c20tr (by decide +kernel) c20tl_closed c20tr_closed
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 711179287
noncomputable def c21tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d000b0c1330403d00070010000c0030300c1
noncomputable def c21tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f33c0830e3008302cc0b30e
noncomputable def c21t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c21tl c21tr
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c21t⟩
theorem c21tl_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tl.values = true := by
  decide +kernel
theorem c21tr_closed : every (GhostNGram.checkLocal c21M c21S 1) c21tr.values = true := by
  decide +kernel
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c21tl c21tr (by decide +kernel) c21tl_closed c21tr_closed
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 717579287
noncomputable def c22tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d000b0c1330403d00070010000c0030300c1
noncomputable def c22tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f33c0830e3008302cc0b30e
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
noncomputable def c23M : Machine 4 := unpackMachine4 723979287
noncomputable def c23tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf403dc0f70c130040c133040013030f0c3c00000c000c003303001
noncomputable def c23tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf33303cf033cc380330ccf00e3c0800e0c08002c008c02cc0830e
noncomputable def c23t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c23tl c23tr
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c23t⟩
theorem c23tl_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tl.values = true := by
  decide +kernel
theorem c23tr_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tr.values = true := by
  decide +kernel
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c23tl c23tr (by decide +kernel) c23tl_closed c23tr_closed
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 727179287
noncomputable def c24tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccf703d0cf4cc103070c100f70013c3000133000003000f003030c01
noncomputable def c24tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3cccc0f3c0cf30e00cc333c038f020038302c008c02cc0830e
noncomputable def c24t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c24tl c24tr
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c24t⟩
theorem c24tl_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tl.values = true := by
  decide +kernel
theorem c24tr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tr.values = true := by
  decide +kernel
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c24tl c24tr (by decide +kernel) c24tl_closed c24tr_closed
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 730379287
noncomputable def c25tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f433d33040c1c30403d0004c0c3c30f000000c003303001
noncomputable def c25tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f30ccc033c0cf3330c3b3023c08c02000b0020c0b30e
noncomputable def c25t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c25tl c25tr
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c25t⟩
theorem c25tl_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tl.values = true := by
  decide +kernel
theorem c25tr_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tr.values = true := by
  decide +kernel
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c25tl c25tr (by decide +kernel) c25tl_closed c25tr_closed
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 733579287
noncomputable def c26tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xd193b6edad3464000b6b4d190b6edad0000cc6c80400bbb6cc7000000008804000011ba1901a3b6625b2325eddb73001a200225b006880004080000000040232580001008c96016dcc000b8b6cc70
noncomputable def c26tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xd193b6c5e3000c046e34cd190b6c5e30001b672e6c0030002893000ccc6e24cd1900005a3000c2db3918000636430200008dd0c080006d98ddd01a2016d924068eddb64900000110c080033b6ce46
noncomputable def c26t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805342661) c26tl c26tr
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x6637b76c08d805bdb30edb85b73b6c16d800200010000), (unpackWindows 4 3 5 0x346403440030000), c26t⟩
theorem c26tl_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tl.values = true := by
  decide +kernel
theorem c26tr_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tr.values = true := by
  decide +kernel
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 2) c26t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805342661) c26tl c26tr (by decide +kernel) c26tl_closed c26tr_closed
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 739979287
noncomputable def c27tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f433d33040c1c30403d0004c0c3c30f000000c003303001
noncomputable def c27tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f30ccc033c0cf3330cfb3023c08c02000b0020c0b33e
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c27t⟩
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tl.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tr.values = true := by
  decide +kernel
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 743179287
noncomputable def c28tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d000b0c1330403d00070010000c0030300c1
noncomputable def c28tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f33c0833e3008302cc0b33e
noncomputable def c28t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c28tl c28tr
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c28t⟩
theorem c28tl_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tl.values = true := by
  decide +kernel
theorem c28tr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tr.values = true := by
  decide +kernel
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c28tl c28tr (by decide +kernel) c28tl_closed c28tr_closed
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 749579287
noncomputable def c29tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc02000b00200f4cc1f30703d0304001c004c0c0000c00f0330c1
noncomputable def c29tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf303cc033c0cf0f33cf833eccf8f020c0b302fc0bf3e
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c29t⟩
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tl.values = true := by
  decide +kernel
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tr.values = true := by
  decide +kernel
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 755979287
noncomputable def c30tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x13300c0c3c300c00000c003c030c0
noncomputable def c30tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f4cc100f40c10c073013c070c1
noncomputable def c30tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c30tll c30tlr
noncomputable def c30trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfb3023c08c02ccf4002c008302
noncomputable def c30trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf33303cf0330cfb33e00cc333
noncomputable def c30tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c30trl c30trr
noncomputable def c30t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c30tl c30tr
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c30t⟩
theorem c30tll_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tll.values = true := by
  decide +kernel
theorem c30tlr_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tlr.values = true := by
  decide +kernel
theorem c30tl_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c30tll c30tlr (by decide +kernel) c30tll_closed c30tlr_closed
theorem c30trl_closed : every (GhostNGram.checkLocal c30M c30S 1) c30trl.values = true := by
  decide +kernel
theorem c30trr_closed : every (GhostNGram.checkLocal c30M c30S 1) c30trr.values = true := by
  decide +kernel
theorem c30tr_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c30trl c30trr (by decide +kernel) c30trl_closed c30trr_closed
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c30tl c30tr (by decide +kernel) c30tl_closed c30tr_closed
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 759179287
noncomputable def c31tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f433d33040c1c30403d0004c0c3c30f000000c003303001
noncomputable def c31tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f30ccc033c0cf3330cfb3023c08c02000b0020c0b33e
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c31t⟩
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tl.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tr.values = true := by
  decide +kernel
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 765579287
noncomputable def c32tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1778b6cc7401a200225b1ef78b6cc74bbde2db31d1f88800296c00000000402325800010001a20001022f88800296c
noncomputable def c32tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbe22016d924068805b6497e22016d9271190002dad00000008804000011ba193464000b6b40030008dc5
noncomputable def c32tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3098987636) c32tll c32tlr
noncomputable def c32trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1b676e6f119000058b000c000a24eefc0b6cec600008dd0c080030b6cec67bf02db3b1817c0b6cec6
noncomputable def c32trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2fb675f8eef7ed9d7e305dfb675f8c003011b8d37bf0016e2ceefc005b8b305f0016e2cdef7ed9d7e3
noncomputable def c32tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 900064085411) c32trl c32trr
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 279298) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x8d805b16d800200010000), (unpackWindows 14 3 5 0x17c5df87bf0005f1191a32be22fc4406882efbbdef7bc0030000), c32t⟩
theorem c32tll_closed : every (GhostNGram.checkLocal c32M c32S 2) c32tll.values = true := by
  decide +kernel
theorem c32tlr_closed : every (GhostNGram.checkLocal c32M c32S 2) c32tlr.values = true := by
  decide +kernel
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 2) c32tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3098987636) c32tll c32tlr (by decide +kernel) c32tll_closed c32tlr_closed
theorem c32trl_closed : every (GhostNGram.checkLocal c32M c32S 2) c32trl.values = true := by
  decide +kernel
theorem c32trr_closed : every (GhostNGram.checkLocal c32M c32S 2) c32trr.values = true := by
  decide +kernel
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 2) c32tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 900064085411) c32trl c32trr (by decide +kernel) c32trl_closed c32trr_closed
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 2) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 279298) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 714379367
noncomputable def c33t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc0020c0800e00040c10000c00303003d
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c33t⟩
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  decide +kernel
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 4544779387
noncomputable def c34t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3003c0020c0803300040c10000c00303003d
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c34t⟩
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  decide +kernel
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 18624779387
noncomputable def c35tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc3333ccc3f30c0c0000c00f003c0c
noncomputable def c35tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03f4cfdf3f4c3d03043c100f7c3d
noncomputable def c35tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c35tll c35tlr
noncomputable def c35trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f0cc0f333cc033fff40020c08c33
noncomputable def c35trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f3fcfff300ffc3f
noncomputable def c35tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c35trl c35trr
noncomputable def c35t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c35tl c35tr
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c35t⟩
theorem c35tll_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tll.values = true := by
  decide +kernel
theorem c35tlr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tlr.values = true := by
  decide +kernel
theorem c35tl_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c35tll c35tlr (by decide +kernel) c35tll_closed c35tlr_closed
theorem c35trl_closed : every (GhostNGram.checkLocal c35M c35S 1) c35trl.values = true := by
  decide +kernel
theorem c35trr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35trr.values = true := by
  decide +kernel
theorem c35tr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c35trl c35trr (by decide +kernel) c35trl_closed c35trr_closed
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c35tl c35tr (by decide +kernel) c35tl_closed c35tr_closed
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 704779427
noncomputable def c36tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c100f40013ff3ffc0307c3c33f3c000000c0030f3cfc
noncomputable def c36tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f3000830200cc3fd3ff4cfdf0f40fdf3f7ffd
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c36t⟩
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tl.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tr.values = true := by
  decide +kernel
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 714379447
noncomputable def c37tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3003d00008c0c10030700c1000f40001c0004303c000003000cc0f0f001
noncomputable def c37tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f3303cf0033cc0380033003cc3302ccc0b030230008030230c08300e
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c37t⟩
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 2) c37tl.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 2) c37tr.values = true := by
  decide +kernel
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 2) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 707979467
noncomputable def c38tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x65500027d26001a54a7d22921769529f48a4830f40009f4980069509f48a4800000000008017309000002000065400002821769509f48a48
noncomputable def c38tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x5cc3c00025df001a029f492705cc80a7d249c001a009f4927019540029f4980c3d048a7d26019541229f4981732009f49270
noncomputable def c38tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 215298131612256) c38tlll c38tllr
noncomputable def c38tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x65570027d8313d73000027c9555cc00009f2530f5c009f60c400000000840100654000a5df1730f7d22977c00655f48a5df0000000a7d819
noncomputable def c38tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1229f61a4f5da7d229f5555769f48a7d54000600029f550065427d27105730f29f49c4100654a7d27104001a7d229f55
noncomputable def c38tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 407983405440065) c38tlrl c38tlrr
noncomputable def c38tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 407983238584188) c38tll c38tlr
noncomputable def c38trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xc3d700000c2a00000a7d81808c3d700000c0a00001249c686955cc7d249c811955d229f61a400067d249c813d731f4927204000000210602
noncomputable def c38trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x55731f49c80f8655749271a323d731f49c80f8655729f48c2a30f5c27d230a8655709f48c2a30f5ca7d230a8c3d749271a32
noncomputable def c38trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 111424336563242) c38trll c38trlr
noncomputable def c38trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x155cc0027cf4b557300000240c0006000095133d730009f3d2c019529f6105e5cc3c27d84178019509f6105e5cc3ca7d84178f5cc00000903
noncomputable def c38trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x55769f49255cc001a7d2495733d769f49255cc000600a7d56355730029f3d2cf5cc48a7cf4b55731229f3d2c000648a7d563
noncomputable def c38trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 270256533131083) c38trrl c38trrr
noncomputable def c38tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 27869519958) c38trl c38trr
noncomputable def c38t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 215329404344425) c38tl c38tr
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 6 0x48a7c029f0027ca7d209f49f4927d228000a000080000), (unpackWindows 11 3 6 0x155da3d768001a1955cc3d700655730f55730f5cc000180000), c38t⟩
theorem c38tlll_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tlll.values = true := by
  decide +kernel
theorem c38tllr_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tllr.values = true := by
  decide +kernel
theorem c38tll_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 215298131612256) c38tlll c38tllr (by decide +kernel) c38tlll_closed c38tllr_closed
theorem c38tlrl_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tlrl.values = true := by
  decide +kernel
theorem c38tlrr_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tlrr.values = true := by
  decide +kernel
theorem c38tlr_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 407983405440065) c38tlrl c38tlrr (by decide +kernel) c38tlrl_closed c38tlrr_closed
theorem c38tl_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 407983238584188) c38tll c38tlr (by decide +kernel) c38tll_closed c38tlr_closed
theorem c38trll_closed : every (GhostNGram.checkLocal c38M c38S 2) c38trll.values = true := by
  decide +kernel
theorem c38trlr_closed : every (GhostNGram.checkLocal c38M c38S 2) c38trlr.values = true := by
  decide +kernel
theorem c38trl_closed : every (GhostNGram.checkLocal c38M c38S 2) c38trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 111424336563242) c38trll c38trlr (by decide +kernel) c38trll_closed c38trlr_closed
theorem c38trrl_closed : every (GhostNGram.checkLocal c38M c38S 2) c38trrl.values = true := by
  decide +kernel
theorem c38trrr_closed : every (GhostNGram.checkLocal c38M c38S 2) c38trrr.values = true := by
  decide +kernel
theorem c38trr_closed : every (GhostNGram.checkLocal c38M c38S 2) c38trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 270256533131083) c38trrl c38trrr (by decide +kernel) c38trrl_closed c38trrr_closed
theorem c38tr_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 27869519958) c38trl c38trr (by decide +kernel) c38trl_closed c38trr_closed
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 2) c38t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 215329404344425) c38tl c38tr (by decide +kernel) c38tl_closed c38tr_closed
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 711179467
noncomputable def c39tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x2c00803d3307cc1c0f70010304c3c0000c0000070c1
noncomputable def c39tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3c3cc0333c3bf0ec0cff020c3b302f0083023c0b30e
noncomputable def c39t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c39tl c39tr
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c39t⟩
theorem c39tl_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tl.values = true := by
  decide +kernel
theorem c39tr_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tr.values = true := by
  decide +kernel
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c39tl c39tr (by decide +kernel) c39tl_closed c39tr_closed
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 717579467
noncomputable def c40tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x2c00803d3307cc1c0f70010304c3c0000c0000070c1
noncomputable def c40tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3c3cc0333c3bf0ec0cff020c3b302f0083023c0b30e
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c40t⟩
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tl.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tr.values = true := by
  decide +kernel
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 723979467
noncomputable def c41tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xd19805ba31b466016e8c4000015ba1901a2002a7b000000022018cd8000b694d9b6e8ecc4b66dba3b3100688000508000000004026c48000100000dba3b31336880029ec
noncomputable def c41tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2d9b005b8d3000c056e34c0030002893cda22dd1d3a3360000483366c016e34c06c8b74b3acdb22dd2cead19800060a00000110c080002b74302346600018a80688b7474e
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805350853) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xad805b16e800280010000), (unpackWindows 11 3 5 0x19b6406cdb36366d68ccd19e6d101a319b00030000), c41t⟩
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 2) c41tl.values = true := by
  decide +kernel
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 2) c41tr.values = true := by
  decide +kernel
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 2) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805350853) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 727179467
noncomputable def c42tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x159a1901a39a3a792768e68e9e40000000880676880029e4000000004026c4800010001a20001420068800a9e4
noncomputable def c42tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb467476696633b668ecc534674766964003000acc58cd8000b294d198059a31b46601668c4003668ecc5
noncomputable def c42tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 85826073) c42tll c42tlr
noncomputable def c42trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x688b3474eb4662cd2ce8d19bb34b3ab466ecd2ce8d19800062a0000acd0c080003b34302b4660001828d198b34b3a
noncomputable def c42trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8ced476634c00301598d3000d476634c003000289301a2ecd1d3a768bb3474e8cd8000120e33b00598d3
noncomputable def c42tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2708122847054) c42trl c42trr
noncomputable def c42t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 279298) c42tl c42tr
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x51d902b20165d9a0b34cd1c00280010000), (unpackWindows 8 3 5 0x8ced68ccd19ced101a319b00030000), c42t⟩
theorem c42tll_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tll.values = true := by
  decide +kernel
theorem c42tlr_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tlr.values = true := by
  decide +kernel
theorem c42tl_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 85826073) c42tll c42tlr (by decide +kernel) c42tll_closed c42tlr_closed
theorem c42trl_closed : every (GhostNGram.checkLocal c42M c42S 2) c42trl.values = true := by
  decide +kernel
theorem c42trr_closed : every (GhostNGram.checkLocal c42M c42S 2) c42trr.values = true := by
  decide +kernel
theorem c42tr_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2708122847054) c42trl c42trr (by decide +kernel) c42trl_closed c42trr_closed
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 2) c42t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 279298) c42tl c42tr (by decide +kernel) c42tl_closed c42tr_closed
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 730379467
noncomputable def c43tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9b23da627d000000022019b22000a7d0068800a9f401a3da627d276d8bb4c3805b78ed30e00688000508000000004026c4800010005b62ed30e276de3b4c38
noncomputable def c43tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x443020000aed0c09919d31da59002dda63bb633b7698eed000c002bb14000531da598cd8000ba94d19805da31646601768c4d19d31da59
noncomputable def c43tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1432089) c43tll c43tlr
noncomputable def c43trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x68e3b474e9b238ed1d3a336768ef4601a22ed1d3a6c88bb474e3467477acc9919d1deb326466000182800051deb1a346600018a8003768ef46
noncomputable def c43trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb768edfb8cedda3b7ec003015d8d3000d4c7634e336531d8d38cd8000120c003000289364662ed1988d19e3b466264678ed198a336005d8d3
noncomputable def c43tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 900210574946) c43trl c43trr
noncomputable def c43t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 104547074) c43tl c43tr
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x298e815d00bbda631da0bb4ed1c00280010000), (unpackWindows 9 3 5 0x4676002cc8ccd19cd9101a319b00030000), c43t⟩
theorem c43tll_closed : every (GhostNGram.checkLocal c43M c43S 2) c43tll.values = true := by
  decide +kernel
theorem c43tlr_closed : every (GhostNGram.checkLocal c43M c43S 2) c43tlr.values = true := by
  decide +kernel
theorem c43tl_closed : every (GhostNGram.checkLocal c43M c43S 2) c43tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1432089) c43tll c43tlr (by decide +kernel) c43tll_closed c43tlr_closed
theorem c43trl_closed : every (GhostNGram.checkLocal c43M c43S 2) c43trl.values = true := by
  decide +kernel
theorem c43trr_closed : every (GhostNGram.checkLocal c43M c43S 2) c43trr.values = true := by
  decide +kernel
theorem c43tr_closed : every (GhostNGram.checkLocal c43M c43S 2) c43tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 900210574946) c43trl c43trr (by decide +kernel) c43trl_closed c43trr_closed
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 2) c43t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 104547074) c43tl c43tr (by decide +kernel) c43tl_closed c43tr_closed
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 743179467
noncomputable def c44tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x2c00803d3307cc1c0f70010304c3c0000c0000070c1
noncomputable def c44tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3c3cc0333cfbf3ec0cff020cfb302f0083023c0b33e
noncomputable def c44t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c44tl c44tr
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c44t⟩
theorem c44tl_closed : every (GhostNGram.checkLocal c44M c44S 1) c44tl.values = true := by
  decide +kernel
theorem c44tr_closed : every (GhostNGram.checkLocal c44M c44S 1) c44tr.values = true := by
  decide +kernel
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c44tl c44tr (by decide +kernel) c44tl_closed c44tr_closed
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 749579467
noncomputable def c45tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc02000b00200f4cc1f30703d0304001c004c3c0000c00f0f30c1
noncomputable def c45tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf303cc033c0cf0f33cf833eccf8f020c0b302fc0bf3e
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c45t⟩
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tl.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tr.values = true := by
  decide +kernel
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 755979467
noncomputable def c46tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c304000100304303c000003000cc0000cfc
noncomputable def c46tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc0033f00cc0302f00f400023c008333e
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c46t⟩
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tl.values = true := by
  decide +kernel
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tr.values = true := by
  decide +kernel
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 2) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 759179467
noncomputable def c47tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x577064069e36faf401a7dc46bd0000000220101a6002abd0069deefaf400000000402ac4800010001a60001420069eeefaf4
noncomputable def c47tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x37711ecd000d7bbfb340036eefecd000d8dbfb34d3a805dc310001b7f7064000623dc199d58000ba94003000aecd
noncomputable def c47tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98556953) c47tll c47tlr
noncomputable def c47trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x34ebbbdeef800047b830234ea00018a8d3adef7bbe00000110c080002bb830201a7bbddf54069e3777d501a7dc6df540003fb8302
noncomputable def c47trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3623d9e3000c057678c0035dfd9e3000db7f678e756000048334ebdc6eef8d3a8bb8dc601a62ee23580030002993
noncomputable def c47tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 909160971198) c47trl c47trr
noncomputable def c47t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28419520469) c47tl c47tr
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x623ddbfb77f40ae805dee362ee31bbeef7bdefdc471b7eeefbdde00280010000), (unpackWindows 5 3 5 0x1a7501a73ab00030000), c47t⟩
theorem c47tll_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tll.values = true := by
  decide +kernel
theorem c47tlr_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tlr.values = true := by
  decide +kernel
theorem c47tl_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98556953) c47tll c47tlr (by decide +kernel) c47tll_closed c47tlr_closed
theorem c47trl_closed : every (GhostNGram.checkLocal c47M c47S 2) c47trl.values = true := by
  decide +kernel
theorem c47trr_closed : every (GhostNGram.checkLocal c47M c47S 2) c47trr.values = true := by
  decide +kernel
theorem c47tr_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 909160971198) c47trl c47trr (by decide +kernel) c47trl_closed c47trr_closed
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 2) c47t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28419520469) c47tl c47tr (by decide +kernel) c47tl_closed c47tr_closed
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 8384779487
noncomputable def c48tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f0f3cfcf0c3c0000c00f003c3c
noncomputable def c48tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f403d30f40c13ff3ffc00043c1
noncomputable def c48tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c48tll c48tlr
noncomputable def c48tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fc0ff33c3f303cfcf3ffcc03300083023ff4cfdf3f43fdfff7c33
noncomputable def c48t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c48tl c48tr
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c48t⟩
theorem c48tll_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tll.values = true := by
  decide +kernel
theorem c48tlr_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tlr.values = true := by
  decide +kernel
theorem c48tl_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c48tll c48tlr (by decide +kernel) c48tll_closed c48tlr_closed
theorem c48tr_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tr.values = true := by
  decide +kernel
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c48tl c48tr (by decide +kernel) c48tl_closed c48tr_closed
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 9664779487
noncomputable def c49tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f3cc03f03fc03c03f000000c00f000cc0
noncomputable def c49tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f40c10f0403d3ff3ffcfcf0cfcf3f0001
noncomputable def c49tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c49tll c49tlr
noncomputable def c49trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30200ccffdfff400233f7cfd3cf7f3d03f43fd
noncomputable def c49trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccff3cc3f30ccff3303cfff3
noncomputable def c49tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c49trl c49trr
noncomputable def c49t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c49tl c49tr
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c49t⟩
theorem c49tll_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tll.values = true := by
  decide +kernel
theorem c49tlr_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tlr.values = true := by
  decide +kernel
theorem c49tl_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c49tll c49tlr (by decide +kernel) c49tll_closed c49tlr_closed
theorem c49trl_closed : every (GhostNGram.checkLocal c49M c49S 1) c49trl.values = true := by
  decide +kernel
theorem c49trr_closed : every (GhostNGram.checkLocal c49M c49S 1) c49trr.values = true := by
  decide +kernel
theorem c49tr_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c49trl c49trr (by decide +kernel) c49trl_closed c49trr_closed
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c49tl c49tr (by decide +kernel) c49tl_closed c49tr_closed
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 12224779487
noncomputable def c50tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f0f3c3f03fc030f3f003303c000000c003c03cc0
noncomputable def c50tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d0cf43c100f4c3dfff000133f3cfc3ff00c1
noncomputable def c50tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c50tll c50tlr
noncomputable def c50trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cc333000830200cc3fd3ff4cfdfcf40fdf3f7ffd
noncomputable def c50trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0fffcc00f03cfcf30fccc0f
noncomputable def c50tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c50trl c50trr
noncomputable def c50t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c50tl c50tr
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c50t⟩
theorem c50tll_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tll.values = true := by
  decide +kernel
theorem c50tlr_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tlr.values = true := by
  decide +kernel
theorem c50tl_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c50tll c50tlr (by decide +kernel) c50tll_closed c50tlr_closed
theorem c50trl_closed : every (GhostNGram.checkLocal c50M c50S 1) c50trl.values = true := by
  decide +kernel
theorem c50trr_closed : every (GhostNGram.checkLocal c50M c50S 1) c50trr.values = true := by
  decide +kernel
theorem c50tr_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c50trl c50trr (by decide +kernel) c50trl_closed c50trr_closed
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c50tl c50tr (by decide +kernel) c50tl_closed c50tr_closed
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 14784779487
noncomputable def c51tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3d00f4c3d0307ffc00043c1f3f3c3c33f3c000000c0030f0ffc
noncomputable def c51tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff0fcfc3303cfc3f0c0bffd00083fd33f7cfd3ff4033
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c51t⟩
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tl.values = true := by
  decide +kernel
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tr.values = true := by
  decide +kernel
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 16064779487
noncomputable def c52tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x466c64067cf6d8e40000000880406780088e400000000401f158000100019e00010200678b2d8e4
noncomputable def c52tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x19f39edb1406780596c5019e29edb140030b2dcbd0001b6e6c64cf88002cad000c00232f40034f6dcbd
noncomputable def c52tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 106666777) c52tll c52tlr
noncomputable def c52trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8cd8c09f1ace739ed00000110c09f1a80539ed33e229cf754cf8ce73dd57c6a000a795f1a8a739ed
noncomputable def c52trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdb6e5f6c00301197db000d96e5f6ccf88a7bab7000c0009e4ccf880005a333e20166adccf8ce7bab7
noncomputable def c52tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57893634) c52trl c52trr
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 891340275157) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x273d8a7bdb7396e408c80599ce629cc029cf6d165a00200010000), (unpackWindows 4 3 5 0x33e2033c0030000), c52t⟩
theorem c52tll_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tll.values = true := by
  decide +kernel
theorem c52tlr_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tlr.values = true := by
  decide +kernel
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 106666777) c52tll c52tlr (by decide +kernel) c52tll_closed c52tlr_closed
theorem c52trl_closed : every (GhostNGram.checkLocal c52M c52S 2) c52trl.values = true := by
  decide +kernel
theorem c52trr_closed : every (GhostNGram.checkLocal c52M c52S 2) c52trr.values = true := by
  decide +kernel
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57893634) c52trl c52trr (by decide +kernel) c52trl_closed c52trr_closed
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 2) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 891340275157) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 18624779487
noncomputable def c53tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d03f403d03043c130f4cfc3ff3c000000c0030f0001
noncomputable def c53tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffc3f3f0cc0f3f0fc0020c08ffdf3f43fdfff4033
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c53t⟩
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tl.values = true := by
  decide +kernel
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tr.values = true := by
  decide +kernel
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 21184779487
noncomputable def c54tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f7c3d0f04001030403d3ff0cfcf3f3c000000c0030f3ffc
noncomputable def c54tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff0fcfc3303cfc3f0c0bffd00083fd33f7cfd3ff4033
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c54t⟩
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tl.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tr.values = true := by
  decide +kernel
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 22464779487
noncomputable def c55tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d03f403d03043c130f4cfc3ff3c000000c0030f0001
noncomputable def c55tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffc3f3f0cc0f3f0fc0020c08ffdf3f43fdfff4033
noncomputable def c55t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c55tl c55tr
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c55t⟩
theorem c55tl_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tl.values = true := by
  decide +kernel
theorem c55tr_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tr.values = true := by
  decide +kernel
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c55tl c55tr (by decide +kernel) c55tl_closed c55tr_closed
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 25024779487
noncomputable def c56tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfd03f4cfd30f43c100f7c3d0004cfc3ff3c000000c0030f00c1
noncomputable def c56tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff03cc033f0cc0023ff7ffd0c083f3
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c56t⟩
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tl.values = true := by
  decide +kernel
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tr.values = true := by
  decide +kernel
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 714379567
noncomputable def c57t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0f30c0800e03380c100f4c3c0000c000004002
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c57t⟩
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  decide +kernel
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 18624779587
noncomputable def c58tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff4cfdf3f7c3d00f4c3d03f40c13ff000130f00003003c0033f03c1
noncomputable def c58tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcff0fcfc3303cc302fff400200ccc3f
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c58t⟩
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tl.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tr.values = true := by
  decide +kernel
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 16115987207
noncomputable def c59tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3304c010c04f010300cc00000c003c00001
noncomputable def c59tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f00cc33300fc03e0cf4002030833e
noncomputable def c59t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c59tl c59tr
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c59t⟩
theorem c59tl_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tl.values = true := by
  decide +kernel
theorem c59tr_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tr.values = true := by
  decide +kernel
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c59tl c59tr (by decide +kernel) c59tl_closed c59tr_closed
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 17344787207
noncomputable def c60t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ff03300fccc2030b0c200cf002c0f4002c004000300000100f4c02
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c60t⟩
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  decide +kernel
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 18643987207
noncomputable def c61tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf4303d00004f0c03f3000c010cc00fc0000c00f0000000030000f000f300
noncomputable def c61tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f030fc3c330c0cc0c330cccc00ce0333800020f0f4333d003080033
noncomputable def c61t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3133) c61tl c61tr
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c61t⟩
theorem c61tl_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tl.values = true := by
  decide +kernel
theorem c61tr_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tr.values = true := by
  decide +kernel
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 2) c61t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3133) c61tl c61tr (by decide +kernel) c61tl_closed c61tr_closed
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 18682387207
noncomputable def c62tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f83fe03f80c20f08cfef0f403d30f7c000000c000004002
noncomputable def c62tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc03f30fcc33fff8033f0cfc3f
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c62t⟩
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tl.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tr.values = true := by
  decide +kernel
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 21184787207
noncomputable def c63t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f0ccc03f030833d00080330c04cc00004f000000c00030003d
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c63t⟩
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  decide +kernel
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 22464787267
noncomputable def c64tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0008c002c00f4c0c1000f40002003040001c0004300c000003000cc03300c1
noncomputable def c64tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff003fc03cf0033003ccc0f33030800c2c03083302c0c08c302ccc080033
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c64t⟩
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tl.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tr.values = true := by
  decide +kernel
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 2) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 25024787247
noncomputable def c65tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc02c0f4002c008001c004c0c0000c00f03003d
noncomputable def c65tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0ff0f333cfcf300cf033c308cc2f3080f3
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c65t⟩
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tl.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tr.values = true := by
  decide +kernel
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 25024787267
noncomputable def c66tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc02c0f4002c008001c004c0c0000c00f03003d
noncomputable def c66tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0ff0f333cfcf300cf033c308cc2f3080f3
noncomputable def c66t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c66tl c66tr
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c66t⟩
theorem c66tl_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tl.values = true := by
  decide +kernel
theorem c66tr_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tr.values = true := by
  decide +kernel
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c66tl c66tr (by decide +kernel) c66tl_closed c66tr_closed
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 25024787287
noncomputable def c67tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc02c0f4002c008001c004c0c0000c00f03003d
noncomputable def c67tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0ff0f333cfcf300cf033c308cc2f3080f3
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c67t⟩
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tl.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tr.values = true := by
  decide +kernel
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 25024787467
noncomputable def c68tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc02c0f4002c008001c004c3c0000c00f0f003d
noncomputable def c68tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0ff0f333cfcf300cf033c308cc2f3080f3
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c68t⟩
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tl.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tr.values = true := by
  decide +kernel
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 707995227
noncomputable def c69t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc03d000800e303000100030003000c01
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c69t⟩
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  decide +kernel
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 711195227
noncomputable def c70t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc03d000800e303000100030003000c01
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c70t⟩
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  decide +kernel
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 714395227
noncomputable def c71t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc03d000800e303000100030003000c01
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c71t⟩
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  decide +kernel
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 717595227
noncomputable def c72t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc03d000800e303000100030003000c01
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c72t⟩
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  decide +kernel
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 723995227
noncomputable def c73t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc03d000800e303000100030003000c01
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c73t⟩
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  decide +kernel
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 727195227
noncomputable def c74t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc03d000800e303000100030003000c01
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c74t⟩
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  decide +kernel
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 730395227
noncomputable def c75t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc03d000800e303000100030003000c01
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c75t⟩
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  decide +kernel
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 733595227
noncomputable def c76t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc03d000800e303000100030003000c01
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c76t⟩
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  decide +kernel
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 739995227
noncomputable def c77t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc03d000803e303000100030003000c01
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c77t⟩
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  decide +kernel
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 743195227
noncomputable def c78t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc03d000803e303000100030003000c01
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c78t⟩
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  decide +kernel
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 746395227
noncomputable def c79tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f40023007c0100f7c0c0004c0000030003033001
noncomputable def c79tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3c0cc0f3c3ccc3ef0f803e300bc02c0f8033
noncomputable def c79t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c79tl c79tr
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c79t⟩
theorem c79tl_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tl.values = true := by
  decide +kernel
theorem c79tr_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tr.values = true := by
  decide +kernel
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c79tl c79tr (by decide +kernel) c79tl_closed c79tr_closed
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 755995227
noncomputable def c80tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c330c03300c0ccc00f00000300030000c0
noncomputable def c80tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc03e00cc33300f433d30043013c04002
noncomputable def c80t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c80tl c80tr
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c80t⟩
theorem c80tl_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tl.values = true := by
  decide +kernel
theorem c80tr_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tr.values = true := by
  decide +kernel
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c80tl c80tr (by decide +kernel) c80tl_closed c80tr_closed
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 759195227
noncomputable def c81t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3303cc30200f400200f80013004c00000300030300c1
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c81t⟩
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  decide +kernel
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 765595227
noncomputable def c82t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc03d000803e303000100030003000c01
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c82t⟩
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  decide +kernel
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 704795247
noncomputable def c83tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c00403dc0f7c0c0000c003030001
noncomputable def c83tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333cf033300bc0200cc0f3
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c83t⟩
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tl.values = true := by
  decide +kernel
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tr.values = true := by
  decide +kernel
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 704795267
noncomputable def c84tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c00403dc0f7c0c0000c003030001
noncomputable def c84tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333cf033300bc0200cc0f3
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c84t⟩
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tl.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tr.values = true := by
  decide +kernel
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 704795287
noncomputable def c85tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c00403dc0f7c0c0000c003030001
noncomputable def c85tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333cf033300bc0200cc0f3
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c85t⟩
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tl.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tr.values = true := by
  decide +kernel
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 746395367
noncomputable def c86tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3002300803dc0f4002f0300010000c003033001
noncomputable def c86tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3cccf3f0f803300fb03e30fb033
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c86t⟩
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tl.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tr.values = true := by
  decide +kernel
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 17344795387
noncomputable def c87tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3002300803dc0f4002f0300010000c003033001
noncomputable def c87tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc03fc0fcc3fc3cccf300cf03303cfcf3
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c87t⟩
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tl.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tr.values = true := by
  decide +kernel
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 8384795427
noncomputable def c88tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf0cc0f300c3c0c00f000000c00f003f00
noncomputable def c88tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00cc33303ccf3d00f4c3d0cf4002
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c88t⟩
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tl.values = true := by
  decide +kernel
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tr.values = true := by
  decide +kernel
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 9664795427
noncomputable def c89tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x7cc030f0f3c3c03f000000c00f000cc0
noncomputable def c89tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00cc33303ccf3d00f4c3d0cf4002
noncomputable def c89t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c89tl c89tr
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c89t⟩
theorem c89tl_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tl.values = true := by
  decide +kernel
theorem c89tr_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tr.values = true := by
  decide +kernel
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c89tl c89tr (by decide +kernel) c89tl_closed c89tr_closed
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 10944795427
noncomputable def c90t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0cf000830200cc00100f7c000000c0030f0c3d
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c90t⟩
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  decide +kernel
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 21184795427
noncomputable def c91tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc030f3cc00f00fc03c03f000000c00f000cc0
noncomputable def c91tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303fc00200cc33330f433d000430100f4f3d
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c91t⟩
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tl.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tr.values = true := by
  decide +kernel
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 22464795427
noncomputable def c92tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f7c3d0f07ffc000403df3f3c3c33f3c000000c0030f0ffc
noncomputable def c92tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc03303cc0023ff7ffd0c083f3
noncomputable def c92t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c92tl c92tr
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c92t⟩
theorem c92tl_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tl.values = true := by
  decide +kernel
theorem c92tr_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tr.values = true := by
  decide +kernel
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c92tl c92tr (by decide +kernel) c92tl_closed c92tr_closed
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 23744795427
noncomputable def c93t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff00083c200cc00100f7c000000c0030f0c3d
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c93t⟩
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  decide +kernel
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 707995447
noncomputable def c94t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3303cc00e00f400230380013004c00000300030f3c01
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c94t⟩
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  decide +kernel
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 711195447
noncomputable def c95tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xbc0100f703df0f00010000c0030f3001
noncomputable def c95tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3cccf3f038033300bc02303b033
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c95t⟩
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tl.values = true := by
  decide +kernel
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tr.values = true := by
  decide +kernel
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 714395447
noncomputable def c96tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xbc0100f703df0f00010000c0030f3001
noncomputable def c96tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3cccf3f038033300bc02303b033
noncomputable def c96t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c96tl c96tr
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c96t⟩
theorem c96tl_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tl.values = true := by
  decide +kernel
theorem c96tr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tr.values = true := by
  decide +kernel
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c96tl c96tr (by decide +kernel) c96tl_closed c96tr_closed
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 717595447
noncomputable def c97tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xbc0100f703df0f00010000c0030f3001
noncomputable def c97tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3cccf3f038033300bc02303b033
noncomputable def c97t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c97tl c97tr
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c97t⟩
theorem c97tl_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tl.values = true := by
  decide +kernel
theorem c97tr_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tr.values = true := by
  decide +kernel
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c97tl c97tr (by decide +kernel) c97tl_closed c97tr_closed
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 723995447
noncomputable def c98t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3303cc00e00f40023038001300403c0000c0030f3c01
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c98t⟩
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  decide +kernel
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 727195447
noncomputable def c99t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc00230380330007c010000c0030f003d
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c99t⟩
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  decide +kernel
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 730395447
noncomputable def c100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc0020038c0e0007c010000c0030f003d
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c100t⟩
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  decide +kernel
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 746395447
noncomputable def c101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xbc0100f703df0f00010000c0030f3001
noncomputable def c101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3cccf3f0f8033300bc0230fb033
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c101t⟩
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tl.values = true := by
  decide +kernel
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tr.values = true := by
  decide +kernel
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 704795467
noncomputable def c102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c00403dc0f7c3c0000c0030f0001
noncomputable def c102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333cf033300bc0200cc0f3
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c102t⟩
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tl.values = true := by
  decide +kernel
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tr.values = true := by
  decide +kernel
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 8384795487
noncomputable def c103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3dfcf00010cf0c3cf0f0f3c3300f00fc03c000000c000c03cc0
noncomputable def c103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccf33cff3303cfcf3f0cc00200ccf3df0f433dfcf4333
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c103t⟩
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tl.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tr.values = true := by
  decide +kernel
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 9664795487
noncomputable def c104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0403dfcf3c3c3cf0001f303f003303c000000c003c00c3c
noncomputable def c104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff3cff3303cc0cff0cc00200ccf3df0f433dfcf4333
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c104t⟩
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tl.values = true := by
  decide +kernel
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tr.values = true := by
  decide +kernel
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 21184795487
noncomputable def c105tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff03cc00f00fc03c03f000000c00f000cc0
noncomputable def c105tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc04ffcfff000133f3cfcf0f0f3cfcf03fc
noncomputable def c105tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c105tll c105tlr
noncomputable def c105trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc033f0cc3333cf7f3d30f7c3d0cf4002
noncomputable def c105trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffff3ff3cfff3f0fc0ff
noncomputable def c105tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c105trl c105trr
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c105t⟩
theorem c105tll_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tll.values = true := by
  decide +kernel
theorem c105tlr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tlr.values = true := by
  decide +kernel
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c105tll c105tlr (by decide +kernel) c105tll_closed c105tlr_closed
theorem c105trl_closed : every (GhostNGram.checkLocal c105M c105S 1) c105trl.values = true := by
  decide +kernel
theorem c105trr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105trr.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c105trl c105trr (by decide +kernel) c105trl_closed c105trr_closed
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 22464795487
noncomputable def c106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fdf0f403d30f4cfd0004cfc3ff3c000000c0030f03c1
noncomputable def c106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff0fcfc3303cc302fff400200cfc3f
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c106t⟩
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tl.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tr.values = true := by
  decide +kernel
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 746395567
noncomputable def c107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc02c0f4002c008001c004c3c0000c00f0f003d
noncomputable def c107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cf03303cf0f333fbcfef0f80fec3f8033
noncomputable def c107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c107tl c107tr
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c107t⟩
theorem c107tl_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tl.values = true := by
  decide +kernel
theorem c107tr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tr.values = true := by
  decide +kernel
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c107tl c107tr (by decide +kernel) c107tl_closed c107tr_closed
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 803971207
noncomputable def c108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0400130040c00000c003c00cc0
noncomputable def c108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc33e00cc002330403d0cf403e
noncomputable def c108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c108tl c108tr
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c108t⟩
theorem c108tl_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tl.values = true := by
  decide +kernel
theorem c108tr_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tr.values = true := by
  decide +kernel
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c108tl c108tr (by decide +kernel) c108tl_closed c108tr_closed
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 17443987207
noncomputable def c109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300200f703d000b0010000c000004c01
noncomputable def c109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f00cf03300fc03e030b0c2330b03e
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c109t⟩
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tl.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tr.values = true := by
  decide +kernel
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 21283987207
noncomputable def c110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3304c010c04f010300cc00000c003c00001
noncomputable def c110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f00cc33300fc03e0cf4002030833e
noncomputable def c110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c110tl c110tr
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c110t⟩
theorem c110tl_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tl.values = true := by
  decide +kernel
theorem c110tr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tr.values = true := by
  decide +kernel
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c110tl c110tr (by decide +kernel) c110tl_closed c110tr_closed
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 819843207
noncomputable def c111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc333000803e0cf83013c0400100000c03004cc1
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c111t⟩
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  decide +kernel
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 823051207
noncomputable def c112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc0020c0803e30040c100030000004c0d
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c112t⟩
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  decide +kernel
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 823067207
noncomputable def c113tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0008c0020c037300d0000800c1c030700010000000010c004c0c1
noncomputable def c113tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f3303cc0033c00cc00f3ccc08003ec0c08c3020cc0b003e
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c113t⟩
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 2) c113tl.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 2) c113tr.values = true := by
  decide +kernel
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 2) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 823075207
noncomputable def c114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30023008f0d3304c0d0008f010307001000000130070c1
noncomputable def c114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f3c0cc333cccc33eccf803ecc08f02c0f8033
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c114t⟩
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tl.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tr.values = true := by
  decide +kernel
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 823091267
noncomputable def c115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc0020c0803e30040c1000000c0004c0d
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c115t⟩
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  decide +kernel
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part024
